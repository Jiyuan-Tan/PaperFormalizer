import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { describe, expect, it } from "vitest";
import { startUiServer } from "../../src/ui/server.js";
import type { ToolkitConfig } from "../../src/toolkit/config.js";
import { TOOLKIT_JSON } from "../toolkit/helpers.js";

const SCRIPTS = path.join(__dirname, "..", "..", "scripts");
const run1 = (root: string, slug: string, phase: string) => {
  const run = path.join(root, "runs", slug);
  mkdirSync(path.join(run, "logs"), { recursive: true });
  writeFileSync(path.join(run, "state.json"), JSON.stringify({ verify: { phase, source: { input: `/papers/${slug}`, main_file: "m.tex" } } }));
  return run;
};
const exited = (c: ReturnType<typeof spawn>) => {
  let out = "";
  c.stdout?.on("data", (d) => { out += d; });
  c.stderr?.on("data", (d) => { out += d; });
  return new Promise<{ code: number | null; out: string }>((resolve) => c.on("exit", (code) => resolve({ code, out })));
};

describe("batch jobs: what the owner starts on the page is started by the job attached to the run", () => {
  it("the page writes a start request (once) and starts nothing; the job's watch reports it", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-ui-"));
    const run = run1(root, "b1", "v1_5");
    // the job's driver is the session: here, this test's process
    const watch = spawn(process.execPath, [path.join(SCRIPTS, "orch.mjs"), "watch", "b1", "--toolkit", root, "--starts", "--timeout", "20"], {
      env: { ...process.env, PAPERFORMALIZER_ORCH_TICK_MS: "200", PAPERFORMALIZER_ORCH_SESSION_PID: String(process.pid), PAPERFORMALIZER_ORCH_AGENT: "batch job t" },
    });
    const done = exited(watch);
    for (let k = 0; k < 200 && !existsSync(path.join(run, "orch.json")); k++) await new Promise((r) => setTimeout(r, 50));
    const orch = JSON.parse(readFileSync(path.join(run, "orch.json"), "utf8")) as { starts?: boolean; agent?: string; pid?: number };
    expect(orch).toMatchObject({ starts: true, agent: "batch job t", pid: process.pid });
    const cfg = { toolkitRoot: root, runsDir: path.join(root, "runs"), lib: "Toolkit", papersLib: "Papers", divisions: [], baseLibraries: [], owner: { name: "O" }, leanToolchain: "x" } as unknown as ToolkitConfig;
    const ui = await startUiServer(cfg, { port: 0 });
    try {
      const base = new URL(ui.url).origin;
      const Cookie = ((await fetch(ui.url, { redirect: "manual" })).headers.get("set-cookie") ?? "").split(";")[0]!;
      const act = () => fetch(`${base}/api/runs/b1/action`, { method: "POST", headers: { Cookie, "X-TC": "1" }, body: JSON.stringify({ action: { kind: "resume" } }) });
      const r = await act();
      expect(r.status).toBe(200);
      expect(await r.json()).toMatchObject({ queued: true });
      const req = JSON.parse(readFileSync(path.join(run, "start_request.json"), "utf8")) as { argv: string[]; kind: string };
      expect(req.kind).toBe("resume");
      expect(req.argv).toEqual(["verify", "/papers/b1", "--toolkit", root, "--slug", "b1", "--resume"]);
      // nothing was started here, and a second request waits for the first
      expect(existsSync(path.join(run, "logs", ".run.active"))).toBe(false);
      expect((await act()).status).toBe(409);
      const w = await done;
      expect(w.code).toBe(0);
      expect(w.out).toContain("the owner asked the page to start the run (resume): start `paperformalizer verify /papers/b1");
    } finally {
      watch.kill();
      await ui.close();
    }
  }, 30_000);
});

describe("batch_orch.mjs: a job takes runs from the shared queue, gives each event to the run's agent, and stops on a spent account", () => {
  const UUID = "11111111-2222-3333-4444-555555555555";
  /** A stand-in `codex` on PATH, speaking `--json`: it records each call's argv and prompt, then prints `out`
   *  (JSON events, one per line) and exits with `code`; `failFirst`: the first call exits 1 with nothing; `act`: a
   *  call whose prompt says `when` first runs `node <argv>` (the agent acting on the run). */
  const fakeCodex = (out: object[], code = 0, failFirst = false, act?: { when: string; argv: string[] }) => {
    const dir = mkdtempSync(path.join(tmpdir(), "tc-batch-codex-"));
    const lines = [{ type: "thread.started", thread_id: UUID }, ...out].map((e) => JSON.stringify(e)).join("\n");
    writeFileSync(path.join(dir, "codex.cjs"), `
const fs = require("node:fs"), path = require("node:path");
fs.appendFileSync(path.join(__dirname, "argv"), process.argv.slice(2).join(" ") + "\\n");
const input = fs.readFileSync(0, "utf8");
fs.appendFileSync(path.join(__dirname, "prompt"), input);
const act = ${JSON.stringify(act ?? null)};
if (act && input.includes(act.when)) require("node:child_process").execFileSync(process.execPath, act.argv, { stdio: "ignore" });
if (${failFirst} && !fs.existsSync(path.join(__dirname, "once"))) {
  fs.writeFileSync(path.join(__dirname, "once"), ""); process.exit(1);
}
console.log(${JSON.stringify(lines)});
process.exit(${code});
`);
    return dir;
  };
  const calls = (dir: string) => readFileSync(path.join(dir, "argv"), "utf8").trim().split("\n");
  // one run at work: a paper behind it in the queue is not taken (it would start a real run)
  const driver = (root: string, queue: string, codexDir: string, ...extra: string[]) =>
    exited(spawn(process.execPath, [path.join(SCRIPTS, "batch_orch.mjs"), "--toolkit", root, "--queue", queue, "--runs", "1", "--sandbox", "read-only", ...extra], {
      env: { ...process.env, PAPERFORMALIZER_TEST_CODEX_MOCK: path.join(codexDir, "codex.cjs"), PAPERFORMALIZER_ORCH_TICK_MS: "200", PAPERFORMALIZER_LEAN_LOCAL_ROOT: path.join(root, "local") },
    }));
  const driverEnv = (root: string, queue: string, codexDir: string, env: Record<string, string>, ...extra: string[]) =>
    exited(spawn(process.execPath, [path.join(SCRIPTS, "batch_orch.mjs"), "--toolkit", root, "--queue", queue, "--runs", "1", "--sandbox", "read-only", ...extra], {
      env: { ...process.env, PAPERFORMALIZER_TEST_CODEX_MOCK: path.join(codexDir, "codex.cjs"), PAPERFORMALIZER_ORCH_TICK_MS: "200", PAPERFORMALIZER_LEAN_LOCAL_ROOT: path.join(root, "local"), ...env },
    }));
  /** The run's workspaces on this machine (`<root>/local/ws/`: its own, its promotion's, a study's), and the toolkit's config. */
  const workspaces = (root: string, slug: string) => {
    writeFileSync(path.join(root, "paperformalizer.json"), JSON.stringify(TOOLKIT_JSON));
    const names = [slug, `${slug}.promo`, `study_${slug}__b-x.promo`];
    for (const n of names) mkdirSync(path.join(root, "local", "ws", n, "TC", "tk"), { recursive: true });
    return () => names.filter((n) => existsSync(path.join(root, "local", "ws", n)));
  };

  it("takes a run off the queue and gives its agent the guide and the event; words in a transcript are not the account's", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    const run = run1(root, "d1", "done");
    const left = workspaces(root, "d1");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "# papers\nd1\n");
    const codex = fakeCodex([{ type: "item.completed", item: { type: "agent_message", text: "the paper's usage limit and rate limit are fine" } }]);
    const r = await driver(root, queue, codex);
    expect(r.code).toBe(0);
    // settled: its workspaces released (the marker, then those on this machine removed)
    expect(JSON.parse(readFileSync(path.join(run, "logs", "workspace_released.json"), "utf8"))).toMatchObject({ phase: "done" });
    expect(left()).toEqual([]);
    expect(r.out).toContain("d1: [workspace] d1: released ws/d1, ws/d1.promo, ws/study_d1__b-x.promo");
    expect(readFileSync(queue, "utf8")).toBe("# papers\n");
    const prompt = readFileSync(path.join(codex, "prompt"), "utf8");
    expect(prompt).toContain("orchestrating agent of the PaperFormalizer run `d1`");
    expect(prompt).toContain(path.join(".claude", "skills", "paperformalizer", "SKILL.md"));
    expect(prompt).toContain("session start");
    // the resume it is told to start names the run's own source
    expect(prompt).toContain(`bin/paperformalizer.ts verify /papers/d1 --toolkit ${root} --slug d1 --resume`);
    expect(calls(codex)[0]).toMatch(/^exec --json -m gpt-6\.1-sol -c model_reasoning_effort="high" --sandbox read-only -C \S+ --skip-git-repo-check -o \S+ -$/);
  }, 60_000);

  it("with --batch, sees its runs through and ends, leaving the rest of the queue to the next job", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    run1(root, "b1", "done");
    run1(root, "b2", "done");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "b1\nb2\n");
    const r = await driver(root, queue, fakeCodex([]), "--batch");
    expect(r.code).toBe(75);
    expect(readFileSync(queue, "utf8")).toBe("b2\n");
    expect(r.out).not.toContain("b2: followed");
  }, 60_000);

  it("gives a failed call's event once more, to a fresh conversation", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    run1(root, "d2", "done");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "d2\n");
    const codex = fakeCodex([], 0, true);
    const r = await driver(root, queue, codex);
    expect(r.code).toBe(0);
    expect(calls(codex)).toHaveLength(2);
    expect(calls(codex)[1]).toMatch(/^exec --json -m /);
  }, 60_000);

  it("keeps following a finished run whose agent asks the owner something, until the owner's reply is acted on", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    const run = run1(root, "f1", "done");
    writeFileSync(path.join(run, "orch_requests.json"), JSON.stringify([{ id: "q1", at: "2026-10-15T00:00:00Z", text: "which reading of (3.2) is meant?" }]));
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "f1\n");
    // the agent, told of the owner's reply, settles the request as the skill says (`orch.mjs done`)
    const codex = fakeCodex([], 0, false, { when: "replies on the page (m1)", argv: [path.join(SCRIPTS, "orch.mjs"), "done", "f1", "--toolkit", root, "q1"] });
    let ended = false;
    const job = driver(root, queue, codex).then((r) => { ended = true; return r; });
    // the run is finished, but its agent's question is open: the job stays attached, waiting for the owner
    await new Promise((r) => setTimeout(r, 8_000));
    expect(ended).toBe(false);
    expect(existsSync(path.join(run, "orch.json"))).toBe(true);
    writeFileSync(path.join(run, "orch_messages.json"), JSON.stringify([{ id: "m1", from: "user", re: "q1", text: "the second", at: "2026-10-15T01:00:00Z" }]));
    const r = await job;
    expect(r.code).toBe(0);
    expect(readFileSync(path.join(codex, "prompt"), "utf8")).toContain("the owner replies on the page (m1) to your request q1");
    expect(existsSync(path.join(run, "orch_requests.json"))).toBe(false);
    expect(JSON.parse(readFileSync(path.join(run, "orch_messages.json"), "utf8"))[0].handled).toBe(true);
    expect(readFileSync(queue, "utf8").trim()).toBe("");
  }, 60_000);

  it("asks the agent, once, to clear a request of a finished run whose answers it acted on, and leaves the run when it does", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    const run = run1(root, "a1", "done");
    writeFileSync(path.join(run, "orch_requests.json"), JSON.stringify([{ id: "q1", at: "2026-10-15T00:00:00Z", text: "which reading?" }]));
    writeFileSync(path.join(run, "orch_messages.json"), JSON.stringify([{ id: "m1", from: "user", re: "q1", text: "the second", at: "2026-10-15T01:00:00Z", handled: true }]));
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "a1\n");
    const codex = fakeCodex([], 0, false, { when: "still open on the page", argv: [path.join(SCRIPTS, "orch.mjs"), "done", "a1", "--toolkit", root, "q1"] });
    const r = await driver(root, queue, codex);
    expect(r.out).toContain("a1: finished, its request(s) q1 answered but open");
    expect(readFileSync(path.join(codex, "prompt"), "utf8")).toContain("your request(s) q1 to the owner are still open");
    expect(existsSync(path.join(run, "orch_requests.json"))).toBe(false);
    expect(r.out).toContain("a1: finished, and nothing is left to act on — left");
    expect(r.code).toBe(0);
    expect(readFileSync(queue, "utf8").trim()).toBe("");
  }, 60_000);

  it("tells the agent of a job attached to a finished run its bundle's blocking items again, though they were told before", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    const run = run1(root, "t1", "done");
    mkdirSync(path.join(run, "bundle"), { recursive: true });
    const bundle = JSON.stringify({ todo: { blocking: 2 } });
    writeFileSync(path.join(run, "bundle", "bundle.json"), bundle);
    // told to a session that is gone (the record names this very bundle)
    const sig = createHash("sha256").update(bundle).digest("hex");
    const told = path.join(run, "logs", "bundle_todo.told");
    writeFileSync(told, sig);
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "t1\n");
    const codex = fakeCodex([]);
    const r = await driver(root, queue, codex);
    expect(r.code).toBe(0);
    expect(readFileSync(path.join(codex, "prompt"), "utf8")).toContain("the run's bundle has 2 blocking item(s)");
    // told once to this job's agent (its session start, then the report), and recorded as told again
    expect(calls(codex)).toHaveLength(2);
    expect(readFileSync(told, "utf8")).toBe(sig);
  }, 60_000);

  it("resumes the run's conversation at its next event, refuses a start request the page did not make, and hands the run on at the deadline", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    const run = run1(root, "r1", "v1_5");
    const left = workspaces(root, "r1");
    writeFileSync(path.join(run, "start_request.json"), JSON.stringify({ kind: "resume", argv: ["verify", "/elsewhere", "--toolkit", root, "--slug", "r1", "--resume", "--from-stage", "V1"], command: "x" }));
    writeFileSync(path.join(run, "orch_messages.json"), JSON.stringify([{ id: "m1", from: "user", text: "please look", at: "2026-10-15T00:00:00Z" }]));
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "r1\n");
    const codex = fakeCodex([]);
    const r = await driver(root, queue, codex, "--hours", "0.006", "--grace-min", "0");
    expect(r.code).toBe(75);
    expect(r.out).toContain("start request not taken");
    expect(existsSync(path.join(run, "start_request.json"))).toBe(false);
    const c = calls(codex);
    expect(c.length).toBeGreaterThanOrEqual(2);
    expect(c[1]).toContain(`exec resume --json --skip-git-repo-check -m gpt-6.1-sol -c model_reasoning_effort="high" -c sandbox_mode="read-only" -o`);
    expect(c[1]).toContain(UUID);
    expect(readFileSync(path.join(codex, "prompt"), "utf8")).toContain("the owner writes to you on the page (m1)");
    expect(readFileSync(queue, "utf8")).toBe("r1\n");
    // not settled: its workspaces stay
    expect(existsSync(path.join(run, "logs", "workspace_released.json"))).toBe(false);
    expect(left()).toEqual(["r1", "r1.promo", "study_r1__b-x.promo"]);
  }, 60_000);

  it("tells the agent of a full-auto run halted with nothing running and nobody asked (its halt went by unreported), at most once per wait — not a run that is not full-auto", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    workspaces(root, "fa");
    const run = run1(root, "fa", "formalization");
    const state = JSON.parse(readFileSync(path.join(run, "state.json"), "utf8"));
    writeFileSync(path.join(run, "state.json"), JSON.stringify({ ...state, full_auto: true }));
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "fa\n");
    const codex = fakeCodex([]);
    const env = { BATCH_ORCH_WATCH_S: "1", BATCH_ORCH_AGENT_WAIT_MS: "4000" };
    const r = await driverEnv(root, queue, codex, env, "--hours", "0.004", "--grace-min", "0");
    expect(r.code).toBe(75);
    const prompts = readFileSync(path.join(codex, "prompt"), "utf8");
    expect(prompts).toContain("session start");
    expect(prompts).toContain("fa: the run is halted and nothing is running, and nobody is asked anything");
    const told = r.out.split("\n").filter((l) => l.includes("fa: halted, nothing running, nobody asked"));
    // ~14 s of job: told more than once, but not at every 1-s watch
    expect(told.length).toBeGreaterThanOrEqual(2);
    expect(told.length).toBeLessThanOrEqual(4);

    // the same run, not full-auto: it waits for the owner, and only the session start reaches the agent
    const root2 = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    workspaces(root2, "nf");
    run1(root2, "nf", "formalization");
    const queue2 = path.join(root2, "queue.txt");
    writeFileSync(queue2, "nf\n");
    const codex2 = fakeCodex([]);
    const r2 = await driverEnv(root2, queue2, codex2, env, "--hours", "0.002", "--grace-min", "0");
    expect(r2.code).toBe(75);
    expect(r2.out).not.toContain("nobody asked");
    expect(calls(codex2)).toHaveLength(1);
  }, 90_000);

  it("signalled, puts its unfinished runs back in the queue before waiting for its agents (a requeue's SIGKILL comes 30 s on)", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    run1(root, "k1", "v1_5");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "k1\n");
    // an agent still at work when the signal comes: it ignores SIGTERM, so the driver's wait for it runs its full 40 s
    const codex = mkdtempSync(path.join(tmpdir(), "tc-batch-codex-"));
    writeFileSync(path.join(codex, "codex.cjs"), `
require("node:fs").writeFileSync(require("node:path").join(__dirname, "called"), "");
process.on("SIGTERM", () => {});
setTimeout(() => process.exit(0), 120_000);
`);
    const c = spawn(process.execPath, [path.join(SCRIPTS, "batch_orch.mjs"), "--toolkit", root, "--queue", queue, "--runs", "1", "--sandbox", "read-only"], {
      env: { ...process.env, PAPERFORMALIZER_TEST_CODEX_MOCK: path.join(codex, "codex.cjs"), PAPERFORMALIZER_ORCH_TICK_MS: "200", PAPERFORMALIZER_LEAN_LOCAL_ROOT: path.join(root, "local") },
    });
    const job = exited(c);
    try {
      for (let k = 0; k < 150 && !existsSync(path.join(codex, "called")); k++) await new Promise((r) => setTimeout(r, 200));
      expect(existsSync(path.join(codex, "called"))).toBe(true);
      expect(readFileSync(queue, "utf8").trim()).toBe("");
      c.kill("SIGTERM");
      // well inside Slurm's KillWait, while the driver still waits for its agent
      await new Promise((r) => setTimeout(r, 3_000));
      expect(readFileSync(queue, "utf8")).toBe("k1\n");
    } finally {
      c.kill("SIGKILL");
    }
    const r = await job;
    expect(r.out).toContain("signalled: k1 put back in the queue first");
  }, 60_000);

  it("stops at a spent account: the run goes back to the queue, the reason is kept, and no successor is asked for", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    run1(root, "s1", "v1_5");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "s1\nnext=/papers/next\n");
    const r = await driver(root, queue, fakeCodex([{ type: "turn.failed", error: { message: "You have hit your usage limit." } }], 1));
    expect(r.code).toBe(76);
    expect(r.out).toContain("STOP: the Codex account looks spent");
    // the unfinished run is back at the head; the paper not yet taken stays
    expect(readFileSync(queue, "utf8")).toBe("s1\nnext=/papers/next\n");
    expect(readFileSync(`${queue}.stopped`, "utf8")).toContain("usage limit");
    // detached as it ended: the page shows no job attached
    expect(existsSync(path.join(root, "runs", "s1", "orch.json"))).toBe(false);
  }, 60_000);

  it("puts a run named in <queue>.late back at the head of the late ones, behind the others", async () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-batch-"));
    run1(root, "h1", "v1_5");
    const queue = path.join(root, "queue.txt");
    writeFileSync(queue, "h1\n# medium\nm1=/papers/m1\n# hard\nh2=/papers/h2\n");
    writeFileSync(`${queue}.late`, "# hard\nh1\nh2\n");
    const r = await driver(root, queue, fakeCodex([{ type: "turn.failed", error: { message: "You have hit your usage limit." } }], 1));
    expect(r.code).toBe(76);
    expect(readFileSync(queue, "utf8")).toBe("# medium\nm1=/papers/m1\n# hard\nh1\nh2=/papers/h2\n");
  }, 60_000);
});
