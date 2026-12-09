import { mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { describe, expect, it } from "vitest";
import { activeBudgetReached, activeHours, callIntervalsOf, unionHours } from "../../src/shared/active_time.js";

const H = 3_600_000;
const t0 = Date.parse("2026-12-01T00:00:00.000Z");
const iso = (ms: number): string => new Date(ms).toISOString();

describe("active time", () => {
  it("counts overlapping calls once and the gaps between calls not at all", () => {
    // [0,2h] and [1h,3h] overlap → 3h; [10h,11h] after a 7h wait → 1h more; a reversed interval is ignored
    expect(unionHours([[t0 + 10 * H, t0 + 11 * H], [t0, t0 + 2 * H], [t0 + H, t0 + 3 * H], [t0 + 5 * H, t0 + 4 * H]])).toBeCloseTo(4);
    expect(unionHours([])).toBe(0);
  });

  it("reads a call log whose records carry the END time and the duration, skipping torn lines", () => {
    const text = [
      JSON.stringify({ timestamp: iso(t0 + 2 * H), duration_ms: 2 * H }),
      "{not json",
      JSON.stringify({ timestamp: "nonsense", duration_ms: 5 }),
      "",
    ].join("\n");
    expect(callIntervalsOf(text, "timestamp", "duration_ms")).toEqual([[t0, t0 + 2 * H]]);
  });

  it("adds the calls of the run's own studies, not those of another run whose slug extends it", () => {
    const root = mkdtempSync(path.join(tmpdir(), "tc-active-"));
    const runs = path.join(root, "runs");
    mkdirSync(path.join(runs, "paper_x"), { recursive: true });
    writeFileSync(path.join(runs, "paper_x", "token_usage.jsonl"), `${JSON.stringify({ timestamp: iso(t0 + H), duration_ms: H })}\n`);
    mkdirSync(path.join(runs, "study_paper_x__lem-a"), { recursive: true });
    // a study call overlapping the run's own by half an hour, then one more hour
    writeFileSync(path.join(runs, "study_paper_x__lem-a", "_calls.log"), `${JSON.stringify({ ts: iso(t0 + 2 * H), durationMs: 1.5 * H })}\n`);
    mkdirSync(path.join(runs, "study_paper_x_2__lem-b"), { recursive: true });
    writeFileSync(path.join(runs, "study_paper_x_2__lem-b", "_calls.log"), `${JSON.stringify({ ts: iso(t0 + 50 * H), durationMs: 9 * H })}\n`);
    expect(activeHours(root, "paper_x")).toBeCloseTo(2);
  });

  it("reports a budget only when the run has one, reached at or past it", () => {
    const hours = () => 336;
    expect(activeBudgetReached("/r", "q", {}, hours)).toBeNull();
    expect(activeBudgetReached("/r", "q", { active_budget_hours: null }, hours)).toBeNull();
    expect(activeBudgetReached("/r", "q", { active_budget_hours: 0 }, hours)).toBeNull();
    expect(activeBudgetReached("/r", "q", { active_budget_hours: 336 }, hours)).toEqual({ reached: true, hours: 336, budget: 336 });
    expect(activeBudgetReached("/r", "q", { active_budget_hours: 400 }, hours)).toEqual({ reached: false, hours: 336, budget: 400 });
  });
});
