/**
 * A run's ACTIVE time: the wall-clock hours during which at least one model call of the run was in
 * flight — the union of its call intervals, so parallel calls count once and every wait (for the owner,
 * for an orchestrator's ruling, for a Slurm slot, a halt, a stopped job) counts not at all.
 *
 * The calls are the run's own ledger (`runs/<slug>/token_usage.jsonl`) and the call logs of the studies
 * made for it (`runs/study_<slug>__<name>/_calls.log`). Both record a call when it ENDS, with its
 * duration: the interval is [end − duration, end]. The same rule reads a run of any age, so the hours
 * a run used before its budget was set count toward it.
 *
 * `state.active_budget_hours` (owner-set) caps it: a run that reaches it is stopped by its runner
 * (`startActiveBudgetWatch`), and any later entry writes its report instead (`activeBudgetReached`).
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { TOKEN_USAGE_LEDGER } from "../token_usage.js";
import { runsRoot, verifyRunDir } from "../paths.js";

/** One call: [start, end] in epoch ms. */
export type CallInterval = readonly [number, number];

/** How often a runner under a budget looks at its active time. */
export const ACTIVE_BUDGET_CHECK_MS = 5 * 60_000;

/** Written in the run dir when the runner stopped the run at its budget (what the analysis reads). */
export const ACTIVE_BUDGET_MARKER = "active_budget_reached.json";

/** Hours covered by the union of `intervals` (any order, overlaps merged, empty or reversed ones ignored). */
export function unionHours(intervals: readonly CallInterval[]): number {
  const iv = intervals.filter(([s, e]) => Number.isFinite(s) && Number.isFinite(e) && e > s).slice().sort((a, b) => a[0] - b[0]);
  let total = 0;
  let cur: [number, number] | null = null;
  for (const [s, e] of iv) {
    if (cur && s <= cur[1]) cur[1] = Math.max(cur[1], e);
    else {
      if (cur) total += cur[1] - cur[0];
      cur = [s, e];
    }
  }
  if (cur) total += cur[1] - cur[0];
  return total / 3_600_000;
}

/** The intervals of one JSONL call log: `endKey` the ISO end time, `durKey` the duration in ms. Bad lines are skipped. */
export function callIntervalsOf(text: string, endKey: string, durKey: string): CallInterval[] {
  const out: CallInterval[] = [];
  for (const line of text.split("\n")) {
    if (!line.trim()) continue;
    try {
      const rec = JSON.parse(line) as Record<string, unknown>;
      const end = Date.parse(String(rec[endKey]));
      const dur = Number(rec[durKey] ?? 0);
      if (Number.isFinite(end) && Number.isFinite(dur) && dur >= 0) out.push([end - dur, end]);
    } catch {
      /* a torn or foreign line */
    }
  }
  return out;
}

const read = (file: string): string => {
  try {
    return readFileSync(file, "utf8");
  } catch {
    return "";
  }
};

/** Every call of run `qid`: its ledger plus its own studies' call logs. */
export function runCallIntervals(repoRoot: string, qid: string): CallInterval[] {
  const out = callIntervalsOf(read(path.join(verifyRunDir(repoRoot, qid), TOKEN_USAGE_LEDGER)), "timestamp", "duration_ms");
  const runs = runsRoot(repoRoot);
  let names: string[] = [];
  try {
    names = readdirSync(runs);
  } catch {
    /* no runs dir */
  }
  for (const name of names) {
    if (!name.startsWith(`study_${qid}__`)) continue;
    const log = path.join(runs, name, "_calls.log");
    if (existsSync(log)) out.push(...callIntervalsOf(read(log), "ts", "durationMs"));
  }
  return out;
}

/** Run `qid`'s active hours so far. */
export function activeHours(repoRoot: string, qid: string): number {
  return unionHours(runCallIntervals(repoRoot, qid));
}

/** The run's budget when it has one (a positive number of hours), else null. */
export function activeBudgetOf(state: { active_budget_hours?: number | null }): number | null {
  const b = state.active_budget_hours;
  return typeof b === "number" && Number.isFinite(b) && b > 0 ? b : null;
}

/**
 * Whether run `qid` has used its budget: null when it has none; else its hours and budget, `reached`
 * when the hours are at or past it.
 */
export function activeBudgetReached(
  repoRoot: string,
  qid: string,
  state: { active_budget_hours?: number | null },
  hoursOf: (repoRoot: string, qid: string) => number = activeHours,
): { reached: boolean; hours: number; budget: number } | null {
  const budget = activeBudgetOf(state);
  if (budget === null) return null;
  const hours = hoursOf(repoRoot, qid);
  return { reached: hours >= budget, hours, budget };
}
