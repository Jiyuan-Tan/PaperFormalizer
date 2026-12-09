// The owner's settings for a batch of runs that are not running: an active-time budget
// (`state.active_budget_hours`, src/shared/active_time.ts), and optionally `--persist` and `--full-auto`
// (both latching, as `verify --persist` / `--full-auto` set them). Prints each run's active hours so far.
// A run whose runner is alive is refused (its runner owns state.json). `--dry-run` changes nothing.
//
//   npx tsx scripts/set_active_budget.ts <toolkit> --hours <h> [--persist] [--full-auto] [--dry-run] <slug>…
import path from "node:path";
import process from "node:process";
import { activeHours } from "../src/shared/active_time.js";
import { heartbeatLiveness } from "../src/shared/run_heartbeat.js";
import { logsDir } from "../src/paths.js";
import { loadState, saveState } from "../src/state.js";

const argv = process.argv.slice(2);
const flag = (name: string): boolean => {
  const i = argv.indexOf(name);
  if (i < 0) return false;
  argv.splice(i, 1);
  return true;
};
const persist = flag("--persist");
const fullAuto = flag("--full-auto");
const dryRun = flag("--dry-run");
const hi = argv.indexOf("--hours");
const hours = hi >= 0 ? Number(argv.splice(hi, 2)[1]) : NaN;
const [toolkit, ...slugs] = argv;
if (!toolkit || slugs.length === 0 || !(hours > 0)) {
  console.error("usage: npx tsx scripts/set_active_budget.ts <toolkit> --hours <h> [--persist] [--full-auto] [--dry-run] <slug>…");
  process.exit(2);
}
let refused = 0;
for (const slug of slugs) {
  const live = heartbeatLiveness(path.join(logsDir(toolkit, slug), ".run.active"));
  const used = activeHours(toolkit, slug);
  if (live.live) {
    console.log(`${slug}\trefused: its runner is alive (${live.why}${live.pid ? `, pid ${live.pid}` : ""}${live.elsewhere ? `, on ${live.elsewhere}` : ""})`);
    refused += 1;
    continue;
  }
  const state = await loadState(toolkit, slug);
  state.active_budget_hours = hours;
  if (persist) state.persist = true;
  if (fullAuto) state.full_auto = true;
  if (!dryRun) await saveState(toolkit, slug, state);
  console.log(`${slug}\t${used.toFixed(1)} h used of ${hours} h\tpersist=${state.persist === true}\tfull_auto=${state.full_auto === true}${dryRun ? "\t(dry run)" : ""}`);
}
process.exit(refused > 0 ? 1 : 0);
