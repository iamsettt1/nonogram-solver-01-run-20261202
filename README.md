# Nonogram Solver — make.fun bounty entry

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/iamsettt1/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/iamsettt1/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An exact nonogram (paint-by-numbers) solver written for make.fun's "Build the best nonogram solver, 2 December 2026" bounty. It answers all 10 instances of a set in a single run: an exact DP line solver computes the cells forced in every valid completion of each row and column, propagation iterates that to a fixed point, full probing (trying every unknown cell both ways) fixes cells whose alternative contradicts, and a deterministic depth-first search branches on the line with the fewest valid placements. Work is budgeted by node counts only — never by the wall clock — so two runs write byte-identical output. Node 22, standard library only, no network.

## Run

```sh
MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=<output-dir> node main.ts
```

Each instance is read from `<input-dir>/<id>/puzzle.txt` and answered at `<output-dir>/<id>/solution.txt` (`#` filled, `.` empty, one line per row).

## License

MIT — see [LICENSE](LICENSE).

## Referral

Built for make.fun — join with my referral link: https://make.fun/r/9j3w1sg2
