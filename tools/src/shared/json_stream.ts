// Large JSON stores written and read element by element (2026-11-27): a store whose text passes V8's
// longest string (~512 MiB) can be neither `JSON.stringify`d nor read whole (`readFile` + `JSON.parse`).
// The toolkit graph (344 MB over 113 papers on 11-09; 402 papers by 11-27) and the whole library's
// graph scan are such stores. The file stays one plain JSON object — every other key small, the large
// ones top-level arrays written one element per line — so any JSON reader still reads it.
import { createReadStream, createWriteStream } from "node:fs";
import { mkdir, rm } from "node:fs/promises";
import path from "node:path";
import { renameWithRetry } from "./json_atomic.js";

/** A string's next quote or backslash. */
const STRING_STOP = /["\\]/g;

/** What an element of a streamed array may be: `object` (the statement store's entries), or `any`
 *  object or array (the graph's nodes and edges). A string, number or literal element is refused. */
export type StreamedElements = "object" | "any";

/**
 * The elements of the top-level arrays `keys` of the JSON object `source` (a file, or text chunks),
 * each parsed alone as the text is read (`{ key, value }`); returns the object with those arrays
 * empty (parsed). A character scan that tracks strings and nesting: an element is the text of one
 * object or array directly inside one of those arrays. `label` names the source in errors.
 */
export async function* streamJsonArrays(
  source: string | AsyncIterable<string>, keys: readonly string[], opts: { label?: string; elements?: StreamedElements } = {},
): AsyncGenerator<{ key: string; value: unknown }, unknown> {
  const label = opts.label ?? (typeof source === "string" ? source : "the JSON text");
  const what = opts.elements === "object" ? "an object" : "an object or an array";
  const keyAt = new RegExp(`"(${keys.map((k) => k.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|")})"\\s*:\\s*$`);
  const chunks = typeof source === "string" ? (createReadStream(source, { encoding: "utf8", highWaterMark: 1 << 20 }) as AsyncIterable<string>) : source;
  let skeleton = ""; // the text but the streamed arrays' elements
  let depth = 0;
  let inStr = false;
  let esc = false;
  let arrayDepth = -1; // the depth inside a streamed array while it is read, else -1
  let arrayKey = "";
  let elem: string | null = null; // an element's text read so far (carried across chunks)
  const refuse = () => new Error(`${label}: an entry of \`${arrayKey}\` is not ${what}`);
  for await (const chunk of chunks) {
    let start = elem !== null ? 0 : -1;
    for (let i = 0; i < chunk.length; i += 1) {
      const c = chunk.charCodeAt(i);
      if (inStr) {
        if (esc) { esc = false; if (start < 0) skeleton += chunk[i]; continue; }
        // to the string's next quote or backslash at once (most of the text is string)
        STRING_STOP.lastIndex = i;
        const j = STRING_STOP.exec(chunk)?.index ?? chunk.length;
        if (start < 0) skeleton += chunk.slice(i, j + 1);
        if (j < chunk.length) { if (chunk.charCodeAt(j) === 0x5c) esc = true; else inStr = false; }
        i = j;
        continue;
      }
      if (c === 0x22) {
        inStr = true;
        if (start < 0) {
          if (arrayDepth >= 0) throw refuse();
          skeleton += '"';
        }
        continue;
      }
      if (c === 0x7b || c === 0x5b) { // { [
        depth += 1;
        if (start >= 0) continue;
        if (arrayDepth >= 0) {
          if (c !== 0x7b && opts.elements === "object") throw refuse();
          start = i;
          elem = "";
          continue;
        }
        if (c === 0x5b && depth === 2) {
          const m = keyAt.exec(skeleton);
          if (m) {
            skeleton += "[]";
            arrayDepth = depth;
            arrayKey = m[1]!;
            continue;
          }
        }
        skeleton += chunk[i];
        continue;
      }
      if (c === 0x7d || c === 0x5d) { // } ]
        depth -= 1;
        if (start >= 0) {
          if (depth === arrayDepth) {
            const text = elem + chunk.slice(start, i + 1);
            elem = null;
            start = -1;
            yield { key: arrayKey, value: JSON.parse(text) };
          }
          continue;
        }
        if (arrayDepth >= 0 && depth === arrayDepth - 1) { arrayDepth = -1; continue; }
        skeleton += chunk[i];
        continue;
      }
      if (start >= 0) continue;
      if (arrayDepth >= 0) {
        if (c === 0x2c || c === 0x20 || c === 0x0a || c === 0x0d || c === 0x09) continue;
        throw refuse();
      }
      skeleton += chunk[i];
    }
    if (start >= 0) elem += chunk.slice(start);
  }
  if (depth !== 0 || inStr || elem !== null) throw new Error(`${label}: the text ends inside a value (truncated?)`);
  return JSON.parse(skeleton);
}

/** The JSON object `source` read whole, its top-level arrays `keys` read element by element (none
 *  of them, nor the file, is ever one string). */
export async function readJsonStreamed<T>(source: string | AsyncIterable<string>, keys: readonly string[], label?: string): Promise<T> {
  const arrays = new Map<string, unknown[]>(keys.map((k) => [k, []]));
  const it = streamJsonArrays(source, keys, label ? { label } : {});
  for (;;) {
    const n = await it.next();
    if (n.done) {
      const obj = n.value as Record<string, unknown>;
      for (const [k, xs] of arrays) if (Array.isArray(obj[k])) obj[k] = xs;
      return obj as T;
    }
    arrays.get(n.value.key)!.push(n.value.value);
  }
}

/** Flush the write buffer at this size. */
const WRITE_CHUNK = 1 << 20;

/**
 * `value` written to `target` atomically (temp + rename, as `writeJsonAtomic`), its top-level arrays
 * `keys` one compact element per line, every other key as `JSON.stringify` writes it: never the
 * whole text as one string. `readJsonStreamed` (or any JSON reader) reads it back.
 */
export async function writeJsonStreamedAtomic(target: string, value: Record<string, unknown>, keys: readonly string[]): Promise<void> {
  await mkdir(path.dirname(target), { recursive: true });
  const temp = `${target}.tmp-${process.pid}-${Date.now()}`;
  const out = createWriteStream(temp, { encoding: "utf8" });
  const failed = new Promise<never>((_, reject) => out.on("error", reject));
  failed.catch(() => {});
  let buf = "";
  const flush = async () => {
    if (!buf) return;
    const text = buf;
    buf = "";
    if (!out.write(text)) await Promise.race([new Promise<void>((resolve) => out.once("drain", () => resolve())), failed]);
  };
  const put = async (s: string) => { buf += s; if (buf.length >= WRITE_CHUNK) await flush(); };
  try {
    await put("{");
    let first = true;
    for (const [k, v] of Object.entries(value)) {
      if (v === undefined) continue;
      await put(`${first ? "\n" : ",\n"}  ${JSON.stringify(k)}: `);
      first = false;
      if (keys.includes(k) && Array.isArray(v)) {
        await put("[");
        for (let i = 0; i < v.length; i += 1) await put(`${i ? ",\n" : "\n"}${JSON.stringify(v[i])}`);
        await put(v.length ? "\n  ]" : "]");
      } else await put(JSON.stringify(v));
    }
    await put(first ? "}\n" : "\n}\n");
    await flush();
    await Promise.race([new Promise<void>((resolve) => out.end(() => resolve())), failed]);
    await renameWithRetry(temp, target);
  } finally {
    out.destroy();
    await rm(temp, { force: true });
  }
}
