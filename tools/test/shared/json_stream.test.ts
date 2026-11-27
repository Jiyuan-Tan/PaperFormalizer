// Large JSON stores written and read element by element (`src/shared/json_stream.ts`): what is
// written reads back equal (by this reader and by `JSON.parse`), whatever the chunking of the text;
// elements that are not objects or arrays, and truncated text, are refused.
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { afterAll, beforeAll, describe, expect, it } from "vitest";
import { readJsonStreamed, streamJsonArrays, writeJsonStreamedAtomic } from "../../src/shared/json_stream.js";
import { readToolkitGraphFile, writeToolkitGraphFile, type ToolkitGraph } from "../../src/proposals/toolkit_graph.js";

let dir: string;
beforeAll(async () => { dir = await mkdtemp(path.join(os.tmpdir(), "json-stream-")); });
afterAll(async () => { await rm(dir, { recursive: true, force: true }); });

/** `text` as chunks of `n` characters. */
async function* chunked(text: string, n: number): AsyncGenerator<string> {
  for (let i = 0; i < text.length; i += n) yield text.slice(i, i + n);
}

const tricky = {
  version: 1,
  note: 'a "quoted" [bracket] {brace} \\ backslash, and "nodes": [1] inside a string',
  nodes: [
    { id: "a", s: "] } [ { \" \\", nested: { xs: [1, [2, { y: "]" }]] } },
    { id: "ü — ∀ x, x = x", empty: {}, list: [] },
  ],
  edges: [["a", "b"], ["b", "c\"]"], []],
  after: { k: [1, 2, 3] },
  empty: [],
};

describe("json_stream", () => {
  it("writes the large arrays one element per line and reads back what it wrote, by itself and by JSON.parse", async () => {
    const f = path.join(dir, "g.json");
    await writeJsonStreamedAtomic(f, tricky, ["nodes", "edges", "empty"]);
    const text = await readFile(f, "utf8");
    expect(JSON.parse(text)).toEqual(tricky);
    expect(text.split("\n").filter((l) => l.startsWith('{"id":'))).toHaveLength(2);
    expect(await readJsonStreamed(f, ["nodes", "edges", "empty"])).toEqual(tricky);
    // only the arrays named are streamed; the rest is the skeleton, parsed whole
    expect(await readJsonStreamed(f, ["edges"])).toEqual(tricky);
  });

  it("reads the same whatever the chunking (one character at a time, odd sizes), pretty-printed text too", async () => {
    const pretty = JSON.stringify(tricky, null, 2);
    for (const n of [1, 2, 3, 7, 64, 1 << 20]) expect(await readJsonStreamed(chunked(pretty, n), ["nodes", "edges"]), `chunk ${n}`).toEqual(tricky);
  });

  it("refuses an element that is neither an object nor an array, and objects-only refuses an array; truncated text is refused", async () => {
    const read = (text: string, elements?: "object" | "any") => (async () => { for await (const _ of streamJsonArrays(chunked(text, 5), ["xs"], { label: "t", ...(elements ? { elements } : {}) })) { /* drain */ } })();
    await expect(read('{"xs": [1]}')).rejects.toThrow(/t: an entry of `xs` is not an object or an array/);
    await expect(read('{"xs": ["s"]}')).rejects.toThrow(/is not an object or an array/);
    await expect(read('{"xs": [[1]]}', "object")).rejects.toThrow(/t: an entry of `xs` is not an object$/);
    await expect(read('{"xs": [{"a": 1}')).rejects.toThrow(/ends inside a value/);
  });

  it("round-trips a toolkit graph through its file", async () => {
    const g: ToolkitGraph = {
      version: 1, built_at: "2026-11-27T00:00:00.000Z", toolkit_prefix: "Toolkit", papers_prefix: "Papers",
      nodes: [{ id: "Toolkit.A.x", layer: "toolkit", kind: "theorem", module: "Toolkit.A", tier: "main" }, { id: "Nat.succ", layer: "base", kind: "base", module: "Init" }],
      edges: [["Toolkit.A.x", "Nat.succ"]],
      excluded_papers: ["Papers.Q"],
    };
    const f = path.join(dir, "toolkit_graph.json");
    await writeToolkitGraphFile(f, g);
    expect(await readToolkitGraphFile(f)).toEqual(g);
    // a graph written whole before (pretty-printed, one string) reads the same
    await writeFile(f, JSON.stringify(g, null, 2));
    expect(await readToolkitGraphFile(f)).toEqual(g);
  });
});
