import { open, readdir, stat, mkdir, readFile, writeFile, copyFile, chmod, unlink } from "node:fs/promises";
import { createHash } from "node:crypto";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { spawnWithInactivityTimeout } from "../workers/spawn.js";
import { codexHome, redactSecrets, resolveProviderAuth, workerEnv } from "../auth.js";
import {
  bashBinary,
  localConfig,
  leanProjectPathFor,
  type LocalConfig,
} from "../local_config.js";
import { MODELS } from "../models.js";
import type { ModelTokenUsage } from "../token_usage.js";
import { sharedLeanLspUrl } from "./shared_lean_lsp_env.js";
import { CALL_TAG_ENV, newCallTag, RUN_TAG_ENV, terminateChildrenOfKind } from "./child_registry.js";
import { assertPromptFits } from "./prompt_budget.js";
import {
  acquireCodexCallSlot,
  CodexAuthError,
  codexAuthDead,
  ensureCodexAuthWarm,
  fatalCodexAuthReason,
  markCodexAuthDead,
  recordCodexAuthOk,
  withCodexHomeLock,
} from "./codex_auth.js";

/** The codex dispatcher: one `codex exec` per call, for every stage and the study pipeline. */
/**
 * Absolute path to the shared Node resolver sourced by every codex shell.
 * Forward slashes so the string survives bash on Windows too.
 */
const NODE_ENV_SCRIPT = path
  .resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..", "scripts", "node_env.sh")
  .replace(/\\/g, "/");

export interface CodexRunInput {
  prompt: string;
  model?: string;
  /**
   * JSON Schema the final reply must satisfy (`codex exec --output-schema`): the API constrains
   * decoding, so the reply is valid JSON of this shape by construction — no loose parsing, no
   * repair tiers. Strict-mode rules apply: every property listed in `required`,
   * `additionalProperties: false` on every object, no `additionalProperties`-typed records
   * (use arrays of keyed items), optional fields as nullable types.
   */
  outputSchema?: Record<string, unknown>;
  reasoningEffort?: "minimal" | "low" | "medium" | "high" | "xhigh";
  cwd: string;
  /**
   * This call intentionally edits production files outside the paper-local
   * scratch directory. Formalization stages F2.5--F4 normally run Codex from
   * `<leanDir>/tmp` so disposable probes cannot pollute the package root; a
   * source-producing nested call (F2 redirect or F3 filler) must opt back into
   * its explicit `cwd`, so the dispatcher and prompt agree on the production
   * tree the worker is meant to edit.
   */
  productionWrite?: boolean;
  /**
   * Lean project's package root when the agent itself runs from a narrower
   * scratch directory. Defaults to the cwd for existing callers.
   */
  leanProjectPath?: string;
  inactivityTimeoutMs?: number;
  startupTimeoutMs?: number;
  /**
   * Configure the `lean-lsp` MCP server for this codex run. `codex exec` does
   * NOT auto-enable MCP — servers must be configured explicitly (per OpenAI
   * Codex docs), so we inject the server inline via `-c mcp_servers.lean-lsp.*`
   * rather than touching global `~/.codex/config.toml`.
   *
   * DEFAULT-ON: every codex call gets lean-lsp unless it explicitly opts out
   * with `leanLsp: false`. Rationale (user policy 2026-06-04): the F2.5 gate
   * was loose precisely because a Lean-reviewing stage lacked lean-lsp and its
   * "required" probes silently no-op'd; making it the default removes that whole
   * class of bug. Stages that never touch Lean pay a lean-lsp cold-start they do
   * not use — opt those out with `leanLsp: false` if the latency matters.
   */
  leanLsp?: boolean;
  /**
   * Enable codex's NATIVE sub-agent fan-out (`spawn_agent`) for THIS call —
   * codex spawning its own server-side worker threads inside one `codex exec`
   * session (distinct from the pipeline's own fan-out of N independent codex
   * processes, which always applies and is what drives per-object accuracy).
   *
   * DEFAULT-OFF (opt-in). Two hard preconditions before setting it true:
   *   1. THIS call's PROMPT must actually invoke `spawn_agent` — otherwise the
   *      flag only registers an idle multi-agent session for no benefit.
   *   2. The call must be dispatched at LOW concurrency (ideally a lone codex,
   *      not inside a wide `mapLimit` wave). Many concurrent multi-agent
   *      sessions DEADLOCK the shared app-server daemon (2026-06-28: a client
   *      parks in `futex_wait` forever while pinging liveness, defeating the
   *      inactivity timeout, so the whole run hangs). The concurrent reviewer/
   *      filler waves must therefore leave this OFF.
   * `PAPERFORMALIZER_CODEX_MULTI_AGENT=1` forces it on globally (escape hatch / debug).
   */
  multiAgent?: boolean;
  /**
   * Enable codex's hosted live web search (`-c tools.web_search=true`: the native
   * Responses `web_search` tool — server-side search + open_page, no approval and
   * NO sandbox network egress). DEFAULT-ON:
   * the tool is inert unless the prompt calls it. Opt out with
   * `webSearch: false` for stages that never touch the web (e.g. pure proof fill)
   * if the extra tool surface is unwanted.
   */
  webSearch?: boolean;
  /** Per-call sandbox narrowing. Cold referees use `read-only`; staged writers
   *  use `workspace-write` even when host configuration permits full access.
   *  A call may never broaden the configured sandbox through this field. */
  sandboxMode?: "read-only" | "workspace-write";
  /** Ignore inherited user config while retaining CODEX_HOME authentication.
   * Cold referees use this so user MCP/tool settings cannot widen the call. */
  ignoreUserConfig?: boolean;
  /** Continue this earlier session with `prompt` as its next message (`codex exec resume`), the whole
   *  conversation so far as its context; the machine rules are in it already. The session must have
   *  been recorded under the active Codex home. Absent: a new session. */
  resume?: CodexSession;
  /** Receives exact cumulative usage from this Codex call (a resumed session's earlier calls not
   *  counted again), including native subagents. */
  onUsage?: (usage: ModelTokenUsage) => void;
  /** Receives the login warm-up call made ahead of this call, when one was (`codexAuthProbe`): a
   *  model call of its own, which the caller's ledger records. */
  onAuthWarmUp?: (call: { model: string; duration_ms: number; success: boolean; usage: ModelTokenUsage | null }) => void;
}

/** One recorded Codex conversation, as a later call continues it (`CodexRunInput.resume`). */
export interface CodexSession {
  id: string;
  /** Its rollout file: a resumed call appends to it. */
  file: string;
  /** Tokens the next message will find in context: the last turn's input and output. */
  contextTokens: number;
}

/** `session` is absent when the call's rollout was not found (telemetry is best-effort). */
export interface CodexRunResult {
  stdout: string;
  stderr: string;
  session?: CodexSession;
}

const CODEX_REASONING_EFFORTS = new Set<CodexRunInput["reasoningEffort"]>([
  "minimal",
  "low",
  "medium",
  "high",
  "xhigh",
]);

/**
 * Resolve a task-scoped operator override without changing the checked-in model plan.
 * This is useful when one coordinated run must pin every Codex role to the same effort;
 * callers that do not set the environment variable retain their normal per-role plan.
 */
export function resolveCodexReasoningEffort(
  requested: CodexRunInput["reasoningEffort"],
): NonNullable<CodexRunInput["reasoningEffort"]> {
  const override = process.env.PAPERFORMALIZER_CODEX_EFFORT_OVERRIDE?.trim();
  if (!override) return requested ?? "high";
  if (!CODEX_REASONING_EFFORTS.has(override as CodexRunInput["reasoningEffort"])) {
    throw new Error(
      `invalid PAPERFORMALIZER_CODEX_EFFORT_OVERRIDE=${JSON.stringify(override)}; ` +
        "expected minimal, low, medium, high, or xhigh",
    );
  }
  return override as NonNullable<CodexRunInput["reasoningEffort"]>;
}

export type CodexSandboxMode = LocalConfig["codexSandbox"];

/**
 * Decide which Codex sandbox can actually execute local tools on this host.
 *
 * `workspace-write` is the portable default. On Linux it requires a working
 * user/network namespace (directly or through bubblewrap). Some managed cluster
 * containers deny both: Codex then starts normally, but every read, shell
 * command, and `apply_patch` fails with `bwrap: loopback: Failed RTM_NEWADDR`.
 * Because detecting that failure does NOT prove the host is otherwise confined,
 * this function never broadens permissions automatically.
 *
 * An operator who has verified an outer sandbox may explicitly opt into Codex's
 * non-bypass `danger-full-access` mode in `tools/config/local.json` or with
 * `PAPERFORMALIZER_CODEX_SANDBOX`. The environment overrides the file. Invalid
 * values fail closed.
 */
export function resolveCodexSandboxMode(args: {
  env?: NodeJS.ProcessEnv;
  configured?: string;
} = {}): CodexSandboxMode {
  const env = args.env ?? process.env;
  const configured = (env.PAPERFORMALIZER_CODEX_SANDBOX ?? args.configured)?.trim();
  if (configured) {
    if (configured === "workspace-write" || configured === "danger-full-access") {
      return configured;
    }
    throw new Error(
      `PAPERFORMALIZER_CODEX_SANDBOX must be workspace-write or danger-full-access; got ${configured}`,
    );
  }
  return "workspace-write";
}

/** Canonical, explicitly configured mode for every real Codex dispatch. */
export function codexSandboxMode(): CodexSandboxMode {
  return resolveCodexSandboxMode({ configured: localConfig().codexSandbox });
}

/** The sandbox a call actually runs under. `danger-full-access` in the config is the operator's
 *  statement that Codex's sandbox cannot start on this host at all, so it is used for EVERY call
 *  and no per-call request replaces it (user directive 2026-09-09). Under `workspace-write` a call
 *  may still narrow itself to `read-only`. */
export function effectiveSandboxMode(
  requested: "read-only" | "workspace-write" | undefined,
  configured: CodexSandboxMode,
): "read-only" | "workspace-write" | "danger-full-access" {
  if (configured === "danger-full-access") return configured;
  return requested ?? configured;
}

/**
 * Inline `-c mcp_servers.lean-lsp.*` flags so codex can call the lean-lsp MCP
 * tools. DEFAULT-ON: emitted for every call unless `input.leanLsp === false`.
 * Forward slashes avoid TOML backslash-escaping on Windows; the Python lean-lsp
 * server accepts them.
 *
 * SHARED-SERVER MODE: when `PAPERFORMALIZER_SHARED_LEAN_LSP_URL` is set (a launcher —
 * e.g. the F3 loop — booted one streamable-HTTP `lean-lsp-mcp` via
 * `startSharedLeanLsp` and exported its URL), every codex run attaches to that
 * ONE server instead of spawning its own stdio `lean-lsp-mcp`/`lake serve`. This
 * collapses N per-process cold-starts to 1 for the whole run, and the warm
 * `lake serve` is shared across the reviewer, its subagents, and the fillers.
 * We DISABLE the inherited stdio `lean-lsp` (so it does not also auto-spawn its
 * own server) and register the shared one under a distinct name. The stdio entry
 * is kept structurally valid (command/args present) but `enabled=false`, so the
 * disable is robust whether or not the global `~/.codex/config.toml` defines
 * `lean-lsp`.
 */
/**
 * Said to every agent (codex and claude workers), after its prompt. An F3 agent whose Lean tools hung on
 * a stalled NFS mount (2026-11-04) built its own: a 64 GB RAM disk in a private mount namespace, a
 * downloaded toolchain, Mathlib's oleans and sources copied 128 at a time — load on the machine and the
 * mount every other run shares. A broken environment is the owner's to fix: the agent says so. Lean-lsp
 * tools that did not come up are not a broken environment: the command line still checks the Lean
 * (a round-A study halted for the owner over that alone, 2026-11-08).
 */
export const MACHINE_RULES =
  "[Machine rules] This machine and its file system are shared with other runs and other people. Do not work around the environment: " +
  "do not download toolchains or packages, copy the toolkit's `.lake` (its packages, builds or sources), mount anything, create namespaces " +
  "(`unshare`), RAM disks or preloaded libraries, or run more than 4 heavy processes at once. Missing lean-lsp tools alone are no reason to stop: " +
  "do the work with the command-line checks the task gives (a targeted `lake build`, `lake env lean` on a file). If Lean itself is missing or hangs " +
  "(`lake build` or `lake env lean` fails to start or is stuck), stop and report it in your answer, in the form the task asks for, instead of building a substitute. " +
  "A `lake build` may first wait its turn for the toolkit's shared build lock (it prints `[lake-lock] waiting`): that is a wait, not a hang — give it a long timeout and let it finish. " +
  "Create, edit or delete only the files your task gives you to write (and scratch in your workspace): the toolkit library, its path dependencies " +
  "and other papers are read-only unless the task names them — a toolkit change goes through promotion. " +
  "Run `lake` commands directly: each queues for the toolkit's build lock by itself (through the pipeline's lake shim). Never take or wrap " +
  "the build lock yourself (never import the pipeline's lock code or touch its lock files): one hold around many builds stops every other paper.";

/** Codex-only: appended after MACHINE_RULES to every `codex exec` prompt (not to Claude workers, whose tools differ).
 *  2026-12-16: the model chose `yield_time_ms` 1000, ~46% of commands came back still running, and every poll turn
 *  re-sent the whole conversation (~94K tokens): polling was ~1/3 of proof-filler input. Caps from codex 0.169's own
 *  tool descriptions: `exec_command` yield 250–30000 ms; an empty `write_stdin` poll waits up to 300000 ms; an `exec`
 *  cell yields after its pragma `yield_time_ms` (default 30000). */
export const CODEX_WAIT_RULES =
  "[Waiting rules] Every turn re-sends this whole conversation, so a command that comes back still running and is then polled costs a full turn per poll. " +
  "Never poll with short waits or `sleep`. Run a command that may take longer than a few seconds (`lake build`, `lake env lean`, a search over `.lake`) " +
  "to completion inside ONE code-mode cell: open the cell with `// @exec: {\"yield_time_ms\": 900000}`, start the command with `tools.exec_command` " +
  "(its `yield_time_ms` is capped at 30000), then, in the same cell, while the result has a `session_id` and no `exit_code`, call " +
  "`tools.write_stdin({session_id, chars: \"\", yield_time_ms: 300000})` (300000 is that call's cap); print only what you need from the end. " +
  "If the cell itself still comes back running, `wait` on it with `yield_time_ms` 300000, and again if needed — a long build or a build-lock wait is not a hang.";

function leanLspCodexFlags(input: CodexRunInput, callTag?: string): string[] {
  if (input.leanLsp === false) return [];
  const cfg = localConfig();
  const projectPath = (input.leanProjectPath ?? leanProjectPathFor(input.cwd)).replace(/\\/g, "/");
  const sharedUrl = sharedLeanLspUrl();
  if (sharedUrl) {
    const kv = [
      // Keep a structurally-valid stdio entry but turn it OFF so it does not
      // spawn its own server alongside the shared one.
      `mcp_servers.lean-lsp.command=${JSON.stringify(cfg.leanLspMcpBinary)}`,
      `mcp_servers.lean-lsp.args=["--lean-project-path", ${JSON.stringify(projectPath)}]`,
      `mcp_servers.lean-lsp.enabled=false`,
      // The shared streamable-HTTP server (one `lake serve` for the whole run).
      `mcp_servers.leanshared.url=${JSON.stringify(sharedUrl)}`,
    ];
    return kv.map((s) => `-c ${shellQuote(s)}`);
  }
  // codex starts the server with a cleared environment, in a session of its own: neither the runner's
  // tag nor the call's reaches it, so a server hung on NFS (its `lake serve`, its `git diff` holding
  // Mathlib's index lock) outlived the call for hours. `env` sets them in front of it (POSIX), so the
  // call's end and the runner's stop find it (`reapCallTag`, `terminateChildren`).
  const tags = [[CALL_TAG_ENV, callTag], [RUN_TAG_ENV, process.env[RUN_TAG_ENV]]].filter((t): t is [string, string] => Boolean(t[1])).map(([k, v]) => `${k}=${v}`);
  const wrap = process.platform !== "win32" && tags.length > 0;
  const argv = [...(wrap ? [...tags, cfg.leanLspMcpBinary] : []), "--lean-project-path", projectPath];
  const kv = [
    `mcp_servers.lean-lsp.command=${JSON.stringify(wrap ? "/usr/bin/env" : cfg.leanLspMcpBinary)}`,
    `mcp_servers.lean-lsp.args=[${argv.map((a) => JSON.stringify(a)).join(", ")}]`,
    `mcp_servers.lean-lsp.env.MCP_TIMEOUT=${JSON.stringify(String(cfg.mcpTimeoutMs))}`,
  ];
  return kv.map((s) => `-c ${shellQuote(s)}`);
}

/**
 * Prepare the SEPARATE codex home used in api mode, and log it in with the key.
 *
 * Why a separate home at all: codex allows exactly one login method per
 * CODEX_HOME. Forcing api auth on a home that holds ChatGPT credentials makes
 * codex DELETE them ("API key login is required, but ChatGPT is currently being
 * used. Logging out."). Pointing api-mode runs at their own home is what keeps
 * `~/.codex` — and the operator's subscription — intact.
 *
 * The operator's global `config.toml` is COPIED in on first creation (not
 * symlinked: codex rewrites its own config, and a symlink would let a pipeline
 * run edit the real one), so model/tool settings carry over. Re-login happens
 * only when the home has no `auth.json` or the configured key changed, tracked
 * by a fingerprint sidecar so the key itself is never re-read from codex's
 * storage format.
 */
const codexApiHomeReady = new Map<string, Promise<void>>();

export async function ensureCodexApiHome(home: string, apiKey: string): Promise<void> {
  const fingerprint = createHash("sha256").update(apiKey).digest("hex");
  const memoKey = `${home}::${fingerprint}`;
  const existing = codexApiHomeReady.get(memoKey);
  if (existing) return existing;
  const task = bootstrapCodexApiHome(home, apiKey, fingerprint);
  codexApiHomeReady.set(memoKey, task);
  try {
    await task;
  } catch (err) {
    // why: a failed bootstrap must not be cached as "ready" for the whole run.
    codexApiHomeReady.delete(memoKey);
    throw err;
  }
}

/** Already logged in with THIS key? (`auth.json` present and the stamp matches.) */
async function codexApiHomeBootstrapped(home: string, fingerprint: string): Promise<boolean> {
  const [stamp, hasAuth] = await Promise.all([
    readFile(codexApiHomeStamp(home), "utf8").then((s) => s.trim()).catch(() => ""),
    stat(path.join(home, "auth.json")).then(() => true).catch(() => false),
  ]);
  return hasAuth && stamp === fingerprint;
}

function codexApiHomeStamp(home: string): string {
  return path.join(home, ".paperformalizer_api_key.sha256");
}

/** Strip the key out of child output before it can reach a run log. */
function redactKey(text: string, apiKey: string): string {
  return apiKey ? text.split(apiKey).join("***") : text;
}

async function bootstrapCodexApiHome(
  home: string,
  apiKey: string,
  fingerprint: string,
): Promise<void> {
  await mkdir(home, { recursive: true });
  // 0700 explicitly: `mkdir`'s mode is masked by the process umask (0002 on this
  // cluster yields 0775), and this directory holds a credential. Best-effort —
  // a filesystem that refuses chmod must not fail the run.
  await chmod(home, 0o700).catch(() => {});
  if (await codexApiHomeBootstrapped(home, fingerprint)) return;
  // Cross-process lock: the in-process memo covers one run's mapLimit fan-out,
  // but concurrent sessions share this tree (and this home). Without it two
  // `codex login` calls race on the same `auth.json` while a third worker is
  // reading it.
  await withCodexHomeLock(home, ".paperformalizer_bootstrap.lock", async () => {
    // Re-check inside the lock: the process we queued behind may have just done it.
    if (await codexApiHomeBootstrapped(home, fingerprint)) return;
    const configPath = path.join(home, "config.toml");
    const operatorConfig = path.join(os.homedir(), ".codex", "config.toml");
    if (!(await stat(configPath).then(() => true).catch(() => false))) {
      await copyFile(operatorConfig, configPath).catch(() => {
        /* no global config to inherit — codex's own defaults apply */
      });
    }
    const result = await spawnWithInactivityTimeout("codex", ["login", "--with-api-key"], {
      cwd: home,
      env: { ...process.env, CODEX_HOME: home, OPENAI_API_KEY: apiKey },
      inactivityTimeoutMs: 2 * 60 * 1000,
      maxTotalMs: 5 * 60 * 1000,
      input: apiKey,
      child: { kind: "codex-login" },
    });
    if (result.exitCode !== 0) {
      throw new CodexRunError(
        `codex login --with-api-key failed in CODEX_HOME=${home} (exit ${result.exitCode}). ` +
          `stderr-tail=${redactKey(result.stderr.trim(), apiKey).slice(-300)}`,
        redactKey(result.stdout, apiKey),
        redactKey(result.stderr, apiKey),
      );
    }
    await writeFile(codexApiHomeStamp(home), `${fingerprint}\n`, { encoding: "utf8", mode: 0o600 });
  });
}

/**
 * Thrown when the codex child was watchdog-killed or exited nonzero. Callers
 * that tolerate job-level failure (the F3 per-job dispatch, bucket fixes)
 * already wrap dispatches in `.catch`; stage-level callers let it propagate so
 * the run fails LOUDLY and resumably — previously a 20-min-inactivity kill
 * returned truncated stdout. `parseStageOutput` now returns `parse_failed`, and
 * callers fail closed instead of advancing on garbage.
 */
export class CodexRunError extends Error {
  constructor(
    message: string,
    public readonly stdout: string,
    public readonly stderr: string,
  ) {
    super(message);
    this.name = "CodexRunError";
  }
}

/** A spent usage window or quota, of a codex or a claude account (`claudeQuotaReason` words a claude
 *  one so): no call on the account passes until the window resets or the account is switched. */
export function isSpentAccountFailure(text: string): boolean {
  return /usage limit|session limit|quota (?:exceeded|exhausted)|exceeded your current quota|insufficient_quota|purchase more credits/i.test(text);
}

/**
 * Server-side conditions that clear on their own within minutes: the model pool at
 * capacity, a 5xx from the API, a 429 rate limit, a dropped connection. NOT a usage-limit / quota exhaustion
 * (those need a different account and are surfaced to the operator unchanged).
 */
export function isTransientCodexFailure(text: string): boolean {
  // A dead login is fatal: codex's own reconnect lines around it must not make it look like a blip.
  if (fatalCodexAuthReason(text)) return false;
  if (isSpentAccountFailure(text)) return false;
  return /at capacity|overloaded|\b429 Too Many Requests|temporarily unavailable|api_error_status[^\n]*5\d\d|\b(?:HTTP|status)[^\n]{0,20}\b50[234]\b|ECONNRESET|ETIMEDOUT|stream disconnected|connection (?:reset|closed) before/i.test(
    text,
  );
}

/** Backoff between attempts, in ms; the length is the retry budget. */
export const CODEX_TRANSIENT_BACKOFF_MS: readonly number[] = [60_000, 180_000];
let transientBackoffMs: readonly number[] = CODEX_TRANSIENT_BACKOFF_MS;
/** Test hook: the retry backoff (pass `CODEX_TRANSIENT_BACKOFF_MS` to restore it). */
export function setCodexTransientBackoffForTest(ms: readonly number[]): void {
  transientBackoffMs = ms;
}

/** Minimum gap between two codex spawns of this process, so a fan-out's token refreshes cannot align. */
export const CODEX_SPAWN_STAGGER_MS = 1_500;
let spawnStaggerMs = CODEX_SPAWN_STAGGER_MS;
let nextSpawnAt = 0;

/** Wait for this spawn's slot: starts are spaced `spawnStaggerMs` apart (sequential calls never wait). */
async function staggerSpawn(): Promise<void> {
  const now = Date.now();
  const at = Math.max(now, nextSpawnAt);
  nextSpawnAt = at + spawnStaggerMs;
  if (at > now) await new Promise((r) => setTimeout(r, at - now));
}

/** Test-only: the spawn stagger (restore with `CODEX_SPAWN_STAGGER_MS`). */
export function setCodexSpawnStaggerForTest(ms: number): void {
  spawnStaggerMs = ms;
  nextSpawnAt = 0;
}

/**
 * A failed call's dead-login error, or null. The first detection under a home records it and stops
 * every in-flight codex child of this process: they share the home, so each would fail the same
 * way (and a retry would only burn time); their `runCodex` then throws the same error.
 */
async function codexAuthFailure(home: string, err: unknown): Promise<CodexAuthError | null> {
  const known = codexAuthDead(home);
  if (known) return known;
  if (!(err instanceof CodexRunError)) return null;
  const reason = fatalCodexAuthReason(`${err.message}\n${err.stderr}`);
  if (!reason) return null;
  const { error, first } = markCodexAuthDead(home, reason);
  if (first) {
    const n = await terminateChildrenOfKind("codex");
    console.warn(`[codex] FATAL: ${error.message}${n > 0 ? ` (stopped ${n} in-flight codex call(s))` : ""}`);
  }
  return error;
}

/** The warm-up call: the smallest reply on the cheapest model, run alone so a refresh happens once. */
async function codexAuthProbe(home: string, report?: CodexRunInput["onAuthWarmUp"]): Promise<void> {
  const started = Date.now();
  let usage: ModelTokenUsage | null = null;
  let success = false;
  try {
    await runCodexOnce({
      onUsage: (u) => { usage = u; },
      prompt: "Reply with the single word OK.",
      cwd: os.tmpdir(),
      model: MODELS.codexMechanical,
      reasoningEffort: "low",
      leanLsp: false,
      webSearch: false,
      multiAgent: false,
      sandboxMode: "read-only",
      ignoreUserConfig: true,
      startupTimeoutMs: 3 * 60_000,
      inactivityTimeoutMs: 3 * 60_000,
    });
    success = true;
  } catch (err) {
    throw (await codexAuthFailure(home, err)) ?? err;
  } finally {
    // Telemetry: a throwing callback never replaces the probe's own outcome.
    try {
      report?.({ model: MODELS.codexMechanical, duration_ms: Date.now() - started, success, usage });
    } catch { /* best-effort */ }
  }
}

/**
 * `runCodexOnce` with a bounded retry on a transient server failure. A capacity blip
 * otherwise turns a 3-hour pipeline into a checkpoint that a human must resume; a quota
 * exhaustion is still thrown at once (the retry would only burn time on a dead account).
 *
 * Subscription login (`codex_auth.ts`): the first call under a home with no recent success is
 * preceded by one warm-up call (concurrent callers wait for it), starts are staggered, calls run
 * one at a time while the access token is near expiry, and a dead login throws `CodexAuthError` at
 * once — never retried — after stopping the sibling calls.
 */
export async function runCodex(input: CodexRunInput): Promise<CodexRunResult> {
  // Every codex call passes here, also one no dispatcher wraps: an over-long prompt is refused
  // before any process starts (the provider would refuse it without saying what filled it).
  assertPromptFits(input.prompt, `codex call (${input.model ?? "default model"}) "${input.prompt.trim().slice(0, 80)}…"`);
  const subscription = resolveProviderAuth("openai").mode !== "api";
  const home = codexHome();
  if (subscription) await ensureCodexAuthWarm(home, () => codexAuthProbe(home, input.onAuthWarmUp));
  for (let attempt = 0; ; attempt += 1) {
    await staggerSpawn();
    const known = subscription ? codexAuthDead(home) : undefined;
    if (known) throw known;
    let out: CodexRunResult;
    // Near the token's expiry the slot is exclusive, so only one call can hit the refresh.
    const releaseSlot = subscription ? await acquireCodexCallSlot(home) : null;
    try {
      out = await runCodexOnce(input);
    } catch (err) {
      await releaseSlot?.();
      const fatal = subscription ? await codexAuthFailure(home, err) : null;
      if (fatal) throw fatal;
      const wait = transientBackoffMs[attempt];
      if (!(err instanceof CodexRunError) || wait === undefined || !isTransientCodexFailure(`${err.message}\n${err.stderr}`)) {
        throw err;
      }
      console.warn(
        `[codex] transient failure (attempt ${attempt + 1}/${transientBackoffMs.length + 1}), ` +
          `retrying in ${Math.round(wait / 1000)}s: ${err.message.slice(0, 200)}`,
      );
      await new Promise((r) => setTimeout(r, wait));
      continue;
    }
    await releaseSlot?.();
    // A reply constrained by a schema is never empty: an empty one is the service dropping the call
    // (several runs lose theirs in the same second), so it is retried like any transient failure.
    const emptyWait = transientBackoffMs[attempt];
    if (input.outputSchema && out.stdout.trim() === "" && emptyWait !== undefined) {
      console.warn(`[codex] empty reply to a schema-constrained call (attempt ${attempt + 1}/${transientBackoffMs.length + 1}), retrying in ${Math.round(emptyWait / 1000)}s`);
      await new Promise((r) => setTimeout(r, emptyWait));
      continue;
    }
    if (subscription) {
      // A sibling found the login dead while this call ran: it was stopped, its output is partial.
      const dead = codexAuthDead(home);
      if (dead) throw dead;
      await recordCodexAuthOk(home);
    }
    return out;
  }
}

async function runCodexOnce(input: CodexRunInput): Promise<CodexRunResult> {
  // Put a Node satisfying `engines.node` on PATH for the shell codex spawns
  // (it runs `npx`/`lake`). Delegated to scripts/node_env.sh — the single
  // resolver shared with the skills and docs — which accepts any Node at or
  // above the floor and finds nvm via $NVM_DIR rather than assuming $HOME.
  // The previous inline `~/.nvm` prelude silently no-opped wherever $NVM_DIR
  // pointed outside $HOME, leaving whatever node was on PATH.
  //
  // Kept non-fatal: `codex` is a standalone binary that need not have node at
  // all, so a machine without one should still reach `codex exec` rather than
  // abort the `&&` chain. node_env.sh prints its own diagnostic to stderr.
  const setup = `. ${shellQuote(NODE_ENV_SCRIPT)} || true`;
  // A call may narrow the configured sandbox, never broaden it — and a configured
  // `danger-full-access` is never replaced: it is the operator's declaration that Codex's namespace
  // sandbox fails on this host (`bwrap: loopback: Failed RTM_NEWADDR`), so any per-call sandbox
  // would start a session in which every read, shell command and apply_patch fails and the model
  // reports "blocked" — the P5 reviser ran that way for weeks and never edited.
  const configuredSandbox = codexSandboxMode();
  const sandboxMode = effectiveSandboxMode(input.sandboxMode, configuredSandbox);
  // Billing path. In api mode the key rides in via `workerEnv()` (which also
  // points CODEX_HOME at the dedicated home) and `forced_login_method="api"`
  // makes the choice explicit, so a home that somehow held ChatGPT credentials
  // fails loudly there instead of quietly billing the subscription. That flag is
  // NEVER emitted in subscription mode: against `~/.codex` it evicts the login.
  const auth = resolveProviderAuth("openai");
  if (auth.mode === "api") {
    // No fail-open `&& auth.apiKey` guard here: skipping the bootstrap on a
    // keyless api resolution would still let `workerEnv()` redirect CODEX_HOME,
    // i.e. run codex against a home that was never logged in. `resolveProviderAuth`
    // already refuses that combination, so this asserts the invariant instead.
    if (!auth.apiKey) throw new Error("codex api auth resolved without a key");
    await ensureCodexApiHome(codexHome(), auth.apiKey);
  }
  const schemaPath = input.outputSchema
    ? path.join(os.tmpdir(), `paperformalizer-output-schema-${process.pid}-${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 8)}.json`)
    : null;
  if (schemaPath) await writeFile(schemaPath, JSON.stringify(input.outputSchema), "utf8");
  const spawnedAt = Date.now();
  // Shared hosts can legitimately queue the code-mode host for several
  // minutes before the first rollout record or child output appears.  A live
  // run on 2026-07-12 took ~229s to reach code-mode startup, so the former
  // 180s default killed healthy queued reviewers.  This remains only the
  // pre-start window; once started, the independent inactivity watchdog below
  // still detects genuinely silent hangs.
  const startupTimeoutMs = input.startupTimeoutMs ?? 10 * 60 * 1000;
  // Per-call marker appended to the prompt and searched for in the rollout
  // file. The old check accepted ANY fresh ~/.codex/sessions/*.jsonl, so with
  // two pipeline runs in flight the OTHER run's session satisfied it and the
  // stuck-startup detector never fired. The marker scopes the check to THIS
  // call; codex records the submitted prompt in the rollout's first records.
  const marker = `paperformalizer-session-marker:${spawnedAt.toString(36)}-${Math.random()
    .toString(36)
    .slice(2, 10)}`;
  // how far into the rollout the marker can sit: the base instructions, then the prompt (with the
  // marker at its end) as JSON — escapes at most double it
  const markerHead = 512 * 1024 + 2 * Buffer.byteLength(input.prompt);
  // A resumed call appends to the session's rollout: its marker is past what the file held before,
  // and the file's counters go on from the earlier calls' totals.
  const resumed = input.resume
    ? { file: input.resume.file, from: (await stat(input.resume.file)).size, before: (await readCodexRollout(input.resume.file))?.usage ?? null }
    : null;
  const findRollout = async (): Promise<string | null> =>
    resumed
      ? (await fileHeadContains(resumed.file, marker, resumed.from + markerHead, resumed.from)) ? resumed.file : null
      : await findCodexSessionFile(spawnedAt, marker, markerHead);
  let started = false;
  // the call's tag, handed to its MCP server too (`leanLspCodexFlags`): what it leaves is reaped with the call
  const callTag = newCallTag();
  const result = await (async () => { try {
  const cmd = [
    // `codex exec` is non-interactive, so approval remains `never`; this selects
    // only the explicitly configured local-tool sandbox. Never use the blanket
    // --dangerously-bypass-approvals-and-sandbox flag.
    `codex exec --sandbox ${sandboxMode}`,
    ...(input.ignoreUserConfig === true ? ["--ignore-user-config"] : []),
    `-C ${shellQuote(input.cwd)}`,
    "--skip-git-repo-check",
    ...(schemaPath ? [`--output-schema ${shellQuote(schemaPath)}`] : []),
    // Windows: the default `elevated` sandbox setup helper fails to spawn on
    // codex-cli 0.133.x (`windows sandbox: spawn setup refresh`, OS error 740 —
    // see openai/codex#24098, #25362). The `unelevated` sandbox is the documented
    // workaround and runs commands fine; verified `SANDBOX_OK`. Key is ignored on
    // non-Windows hosts (the cluster), so it is safe to pass unconditionally.
    //
    // We deliberately do NOT enable `sandbox_workspace_write.network_access`.
    // In workspace-write mode, stages read papers through hosted `web_search`
    // without raw sandbox egress. An explicit danger-full-access machine setting
    // delegates both filesystem and network confinement to the outer environment.
    "-c windows.sandbox=unelevated",
    ...(auth.mode === "api" ? ['-c forced_login_method="api"'] : []),
    // Billing tier, stated explicitly. The server ships `default_service_tier =
    // "priority"` ("Fast": 1.5-2x speed, INCREASED usage) for entitled accounts, so a
    // call that never names a tier silently burns quota faster. `~/.codex/config.toml`
    // opts out, but a call passing `--ignore-user-config` (documented as "Do not load
    // $CODEX_HOME/config.toml") never reads that file. A `-c` override applies in both
    // cases, hence pass it on every call. `shellQuote` wraps the
    // ALREADY-TOML-quoted value so the inner quotes survive the shell and codex parses a
    // TOML string, rather than leaning on its parse-failure->literal-string fallback. The
    // neighbouring `-c` values still ride that fallback (bare words after the shell eats
    // their quotes); do NOT "harmonize" this line back to their style.
    `-c service_tier=${shellQuote('"default"')}`,
    // Default tier is the mechanical model (MODELS.codexMechanical); every hard-math / kernel
    // caller passes an explicit `input.model` (MODELS.codexKernel), so this default only applies
    // to unspecified/clerical codex calls.
    `-c model=${shellQuote(input.model ?? MODELS.codexMechanical)}`,
    `-c model_reasoning_effort=${shellQuote(resolveCodexReasoningEffort(input.reasoningEffort))}`,
    // Hosted live web search (`web_search`, server-side, no sandbox egress).
    // DEFAULT-ON; opt out with `webSearch: false`. Inert unless the prompt calls
    // it. NB: the interactive `--search` flag does NOT exist on `codex exec`;
    // the equivalent is the `tools.web_search` config override.
    `-c tools.web_search=${input.webSearch === false ? "false" : "true"}`,
    // codex's native sub-agent fan-out (`spawn_agent`, a SERVER-SIDE thread inside ONE
    // `codex exec` session — distinct from the pipeline's OWN fan-out of N independent
    // `codex exec` processes via mapLimit, which is where the per-object accuracy comes
    // from and is unaffected by this flag). DORMANT in practice: NO prompt invokes
    // `spawn_agent` — the only mention is the reviewer prompt telling codex NOT to spawn —
    // so enabling it adds a multi-agent session to the shared app-server daemon for no
    // benefit. Under the pipeline's concurrent dispatch (×6) those idle sessions DEADLOCK
    // the daemon (2026-06-28): one client parks in `futex_wait` forever while still emitting
    // liveness pings, so the inactivity timeout below never fires and the run hangs
    // (seen 2× — 6h41m and 29m). Gated OFF by default (OPT-IN): the pipeline already fans out N
    // independent `codex exec` processes itself, so the concurrent reviewer/filler waves (reviewers,
    // proof fillers, …) must NOT also let each codex spawn server-side sub-agents. Enable PER CALL
    // with `multiAgent: true` (see CodexRunInput for the two preconditions — the prompt must use
    // `spawn_agent` AND the call must run at low concurrency), or globally with
    // PAPERFORMALIZER_CODEX_MULTI_AGENT=1 (escape hatch). NOTE: the v2 concurrency knob is
    // `multi_agent.max_concurrent_threads_per_session` — the legacy `agents.max_threads`
    // ERRORS when `multi_agent_v2` is enabled.
    ...(input.multiAgent === false
      ? [
          "-c features.multi_agent_v2=false",
          "-c multi_agent.non_code_mode_only=true",
        ]
      : input.multiAgent === true || process.env.PAPERFORMALIZER_CODEX_MULTI_AGENT === "1"
      ? [
          "-c features.multi_agent_v2=true",
          "-c multi_agent.non_code_mode_only=false",
          "-c multi_agent.max_concurrent_threads_per_session=4",
        ]
      : []),
    ...leanLspCodexFlags(input, callTag),
    // last: `resume` is a subcommand of `codex exec`, and every option above is the parent's
    ...(input.resume ? [`resume ${shellQuote(input.resume.id)} -`] : []),
  ].join(" ");
  const script = `${setup} && ${cmd}`;

  const rules = input.resume ? "" : `${MACHINE_RULES}\n\n${CODEX_WAIT_RULES}\n\n`;
  const promptWithMarker = `${input.prompt}\n\n${rules}[${marker}] — machine tag for run-liveness tracking; ignore.`;
  return await spawnWithInactivityTimeout(bashBinary(), ["-lc", script], {
    cwd: input.cwd,
    // Carries OPENAI_API_KEY + the dedicated CODEX_HOME in api mode; identical
    // to process.env otherwise.
    env: workerEnv(),
    // Fix ②: LONG inactivity timeout — resets on ANY child output, so a worker that is still making
    // progress (a hard lean-lsp elaboration, a slow filler) is NEVER killed and its work is never
    // lost; only a genuinely SILENT hang (no output for the whole window) trips it, and then it throws
    // a resumable CodexRunError (below) rather than hanging. Deliberately NO wall-clock `maxTotalMs`
    // here, since that would kill an actively-producing worker. 25m: because it measures INACTIVITY
    // (no output at all), 25m of total silence is already a strong genuine-hang signal, while a
    // long-but-live proof attempt keeps emitting output and is never cut off.
    inactivityTimeoutMs: input.inactivityTimeoutMs ?? 25 * 60 * 1000,
    input: promptWithMarker,
    child: { kind: "codex", tag: marker },
    callTag,
    liveness: {
      intervalMs: 15_000,
      check: async ({ hasOutput }) => {
        // Once the rollout carries the marker the session has started for good: stop scanning
        // every rollout under the codex home (a readdir+stat walk plus a head read of each sibling's
        // file, over NFS, on every tick for the call's whole life otherwise).
        if (started || (started = (await findRollout()) !== null)) return { ok: true };
        // A codex that is already emitting stdout/stderr has STARTED — the
        // session-rollout marker can lag a slow lean-lsp MCP cold-start, so the
        // marker alone is not a reliable startup signal. Only a codex that is
        // BOTH marker-less AND silent past the startup window is genuinely
        // stuck; a real hang AFTER startup is caught by the inactivity timeout.
        // (`hasOutput` is unambiguous to THIS child, so it also avoids the
        // cross-run session aliasing the marker was added to prevent.)
        if (Date.now() - spawnedAt > startupTimeoutMs && !hasOutput) {
          return {
            ok: false,
            reason: `codex produced no output and no session-rollout marker within ${Math.round(
              startupTimeoutMs / 1000,
            )}s — assumed stuck`,
          };
        }
        return { ok: true };
      },
    },
  }); } finally { if (schemaPath) await unlink(schemaPath).catch(() => {}); } })();
  // Telemetry is best-effort and must never change the model call's outcome.
  let session: CodexSession | undefined;
  let recorded = !resumed;
  try {
    const sessionFile = await findRollout();
    recorded ||= sessionFile !== null;
    const rollout = sessionFile ? await readCodexRollout(sessionFile) : null;
    if (sessionFile && rollout) {
      if (rollout.id) session = { id: rollout.id, file: sessionFile, contextTokens: rollout.contextTokens };
      input.onUsage?.(resumed?.before ? subtractUsage(rollout.usage, resumed.before) : rollout.usage);
    }
  } catch (err) {
    console.warn(`[token-usage] could not read Codex usage: ${String(err)}`);
  }
  const killed =
    result.killedDueToLiveness ??
    (result.killedDueToInactivity
      ? `inactivity timeout (${Math.round((input.inactivityTimeoutMs ?? 25 * 60 * 1000) / 60000)}m without output)`
      : null);
  if (killed) {
    // Redact BEFORE slicing: a key straddling the 300-char cut must not survive
    // in a fragment. These messages are persisted to the run's logs.
    throw new CodexRunError(
      `codex killed: ${killed}. stderr-tail=${redactSecrets(result.stderr.trim()).slice(-300)}`,
      redactSecrets(result.stdout),
      redactSecrets(result.stderr),
    );
  }
  if (result.exitCode !== null && result.exitCode !== 0) {
    throw new CodexRunError(
      `codex exited ${result.exitCode}. stderr-tail=${redactSecrets(result.stderr.trim()).slice(-300)}`,
      redactSecrets(result.stdout),
      redactSecrets(result.stderr),
    );
  }
  // A message that is not in the conversation it was meant for went out without that context.
  if (!recorded) throw new CodexRunError(`codex session ${input.resume!.id} was not continued: its rollout does not hold the message`, redactSecrets(result.stdout), redactSecrets(result.stderr));
  return { stdout: result.stdout, stderr: result.stderr, ...(session ? { session } : {}) };
}

async function findCodexSessionFile(after: number, marker: string, headBytes: number): Promise<string | null> {
  // Must follow the ACTIVE codex home: api mode relocates CODEX_HOME, and a
  // hardcoded `~/.codex/sessions` would then never see the marker, so the
  // startup watchdog would kill every healthy worker at the startup window.
  const root = path.join(codexHome(), "sessions");
  const candidates: string[] = [];
  await collectNewerJsonl(root, after, 3, candidates);
  for (const file of candidates) {
    if (await fileHeadContains(file, marker, headBytes)) return file;
  }
  return null;
}

/** `total` without the part `before` already counted. */
function subtractUsage(total: ModelTokenUsage, before: ModelTokenUsage): ModelTokenUsage {
  const out = { ...total };
  for (const k of Object.keys(out) as (keyof ModelTokenUsage)[]) out[k] = Math.max(0, total[k] - before[k]);
  return out;
}

/** A Codex rollout JSONL: the session's id, its final cumulative token counter, and the context its
 *  last turn left. Null when it holds no counter. */
export async function readCodexRollout(file: string): Promise<{ id: string | null; usage: ModelTokenUsage; contextTokens: number } | null> {
  let latest: ModelTokenUsage | null = null;
  let id: string | null = null;
  let contextTokens = 0;
  for (const line of (await readFile(file, "utf8")).split(/\r?\n/)) {
    if (!line.trim()) continue;
    try {
      const event = JSON.parse(line) as {
        type?: string;
        payload?: {
          type?: string;
          id?: string;
          info?: {
            total_token_usage?: Partial<ModelTokenUsage> & { cache_write_input_tokens?: number };
            last_token_usage?: Partial<ModelTokenUsage>;
          };
        };
      };
      if (event.type === "session_meta") id ??= event.payload?.id ?? null;
      const raw = event.type === "event_msg" && event.payload?.type === "token_count"
        ? event.payload.info?.total_token_usage
        : undefined;
      if (!raw) continue;
      const last = event.payload?.info?.last_token_usage;
      contextTokens = (last?.input_tokens ?? 0) + (last?.output_tokens ?? 0);
      latest = {
        input_tokens: raw.input_tokens ?? 0,
        cached_input_tokens: raw.cached_input_tokens ?? 0,
        cache_creation_input_tokens:
          raw.cache_creation_input_tokens ?? raw.cache_write_input_tokens ?? 0,
        output_tokens: raw.output_tokens ?? 0,
        reasoning_output_tokens: raw.reasoning_output_tokens ?? 0,
        total_tokens: raw.total_tokens ?? (raw.input_tokens ?? 0) + (raw.output_tokens ?? 0),
      };
    } catch {
      // Non-JSON or truncated final lines carry no usable counter.
    }
  }
  return latest && { id, usage: latest, contextTokens };
}

async function collectNewerJsonl(
  dir: string,
  after: number,
  depth: number,
  out: string[],
): Promise<void> {
  let entries;
  try {
    entries = await readdir(dir, { withFileTypes: true });
  } catch {
    return;
  }
  for (const entry of entries) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory() && depth > 0) {
      await collectNewerJsonl(full, after, depth - 1, out);
      continue;
    }
    if (entry.isFile() && entry.name.endsWith(".jsonl")) {
      const s = await stat(full).catch(() => null);
      if (s && s.mtimeMs > after) out.push(full);
    }
  }
}

/** Search a file for `needle` from byte `from` up to byte `limit`, a chunk at a time. The prompt — and the
 * marker at its end — lands in a rollout's first records, after ~20KB of base instructions, so the
 * caller's limit covers the prompt itself: a fixed head missed the marker of every prompt past
 * ~200KB, and with it the call's token usage. */
export async function fileHeadContains(file: string, needle: string, limit: number, from = 0): Promise<boolean> {
  try {
    const fh = await open(file, "r");
    try {
      const chunk = Buffer.alloc(256 * 1024);
      let carry = "";
      for (let pos = from; pos < limit;) {
        const { bytesRead } = await fh.read(chunk, 0, Math.min(chunk.length, limit - pos), pos);
        if (bytesRead === 0) return false;
        const text = carry + chunk.toString("utf8", 0, bytesRead);
        if (text.includes(needle)) return true;
        carry = text.slice(-needle.length);
        pos += bytesRead;
      }
      return false;
    } finally {
      await fh.close();
    }
  } catch {
    return false;
  }
}

function shellQuote(value: string): string {
  return `'${value.replaceAll("'", "'\\''")}'`;
}
