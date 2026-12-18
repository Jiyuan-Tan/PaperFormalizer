// Every study agent call is recorded in the study's own token ledger (`runs/study_<slug>/token_usage.jsonl`),
// as the paper stages' calls are in the paper's: the run's GPT spend is the sum over both.
import { mkdir, mkdtemp, readFile, rm } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { afterEach, describe, expect, it } from "vitest";
import { runFillers } from "../../src/substrate/filler.js";
import { runReviewer } from "../../src/substrate/reviewer.js";
import { runScaffolder } from "../../src/substrate/scaffolder.js";
import type { runCodex } from "../../src/shared/codex.js";
import { writeSkeleton } from "../toolkit/helpers.js";

const tmp: string[] = [];
afterEach(async () => {
  for (const d of tmp.splice(0)) await rm(d, { recursive: true, force: true });
});

const usage = { input_tokens: 1000, cached_input_tokens: 800, cache_creation_input_tokens: 0, output_tokens: 50, reasoning_output_tokens: 5, total_tokens: 1050 };
const codex = (stdout: string): typeof runCodex => async (input) => {
  input.onUsage?.(usage);
  return { stdout, stderr: "" };
};

describe("study token ledger", () => {
  it("records the scaffolder, each filler and the reviewer under their own stage", async () => {
    const root = await mkdtemp(path.join(os.tmpdir(), "study-ledger-"));
    tmp.push(root);
    const toolkit = await writeSkeleton(root);
    const runDir = path.join(root, "runs", "study_x");
    await mkdir(runDir, { recursive: true }); // a study's run record exists before its first call (requirement.md)
    const common = { repoRoot: root, toolkit, runDir, leanDir: path.join(root, "Lean"), modulePrefix: "T.Staging.X" };
    await runScaffolder(
      { ...common, slug: "x", requirement: "r", planMarkdown: null, lastReport: null, lastReview: null, buildRounds: 0, buildCap: 10 },
      { runCodex: codex(JSON.stringify({ decision: "review", plan_markdown: "p", codex_prompts: [] })) },
    );
    await runFillers(
      { ...common, round: 1, concurrency: 1, prompts: [{ id: "a", target_decls: ["f"], prompt: "p" }, { id: "b", target_decls: ["g"], prompt: "p" }] },
      { runCodex: codex("closed f") },
    );
    const checks = { generic: true, reusable: true, standard: true, not_vacuous: true, fulfills_goal: true, sorry_free: true, layered: true, documented: true };
    await runReviewer({ ...common, round: 1, slug: "x", requirement: "r" }, { runCodex: codex(JSON.stringify({ pass: true, findings: "", checks })) });
    const rows = (await readFile(path.join(runDir, "token_usage.jsonl"), "utf8")).trim().split("\n").map((l) => JSON.parse(l));
    expect(rows.map((r) => r.stage)).toEqual(["study scaffolder", "study filler", "study filler", "study reviewer"]);
    expect(rows.every((r) => r.success && r.usage.input_tokens === 1000 && r.provider === "codex")).toBe(true);
  });
});
