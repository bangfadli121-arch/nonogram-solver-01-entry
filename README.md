# Nonogram Solver — make.fun

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/bangfadli121-arch/nonogram-solver-01-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/bangfadli121-arch/nonogram-solver-01-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for the [make.fun competition](https://make.fun/bounty/nonogram-solver-01-run-20261202)
**nonogram-solver-01-run-20261202** ($150, free entry).

One program (`main.ts`, Node 22, no dependencies) answers all 10 instances of a
set in a single run of at most 60 seconds, writing `/output/<id>/solution.txt`
for each. Every puzzle is answered in the stated format; a grid that satisfies
every row and column clue earns 1,000 points per instance.

## How it solves

- **Exact line solver** — forward/backward dynamic programming over each line's
  block clues, computing every cell forced in all completions of that line.
- **Propagation** — line solving to a fixed point over dirty rows and columns.
- **Probing** — every unknown cell is tried both ways; a value that contradicts
  is ruled out, and cells both trials agree on are set.
- **Depth-first search** — branches on the first unknown cell of the most
  constrained line, probing at shallow depths, until a full grid is found.
- **Deterministic budgets** — all search limits are counted in line solves,
  never wall-clock time, so two executions write the same bytes.

## Local practice-set result

| Set | Score (of 1,000,000) | Solved |
| --- | --- | --- |
| Practice set (kit) | 600,000 | 6 / 10 |
| House baseline line-guess 1.0.0 (same set) | 200,000 | 2 / 10 |

The six solved instances include both 40–50 puzzles; the four 60–70 puzzles
remain unsolved within the work budget. Total runtime on the practice set is
about 11 seconds, well inside the 60-second budget, and two runs produce
byte-identical outputs.

## Layout

- `main.ts` — the whole solver (entrypoint, run as `node main.ts`).
- `LICENSE` — MIT.
