---
name: collatz-kill-test
description: Use in the Collatz project before committing to a route and at every route switch, to check whether a fake sequence (shuffled, synthetic, broken-link, 3n-1 or 3n+k, rational cycle) also passes the route's key test, and to bound the most the route could gain against the remaining gap. Offline, about a second. Skip for literature, Lean and map-hygiene work.
---

# Kill test: would a fake pass your test too?

Between 13 and 19 December, 11 of 47 routes the agents dropped died because a fake sequence passed the route's new
test, often after hours of work and once five hours after a teammate had posted the same fake. The referee raised the
3n−1 mirror in 56 of 74 reports. This check takes about a second. Run it:

- **before committing to a route**, on the test or statistic the route will lean on;
- **at every route switch**, on the new route's test, and put the result in the switch's decision item.

The script is `tools/kill_test.py` in this repository (standard library, Python 3.10+). From the repository root:

```sh
python3 -I -B tools/kill_test.py --test my_test.py:test             # stretches of trajectories (escape, statistics)
python3 -I -B tools/kill_test.py --on cycle --test my_test.py:test  # one period of a cycle
python3 -I -B tools/kill_test.py --expr "lambda s: s.odd / s.n"     # a one-line test
python3 -I -B tools/kill_test.py maxgain --gap .01743 --gain 9.3e-11
```

## Write the test

A Python function of one object `s` that returns `True`/`False` (the object meets the condition your route says a
counterexample must meet) or a number (the statistic your route measures). `s` has:

| Attribute | Meaning |
|---|---|
| `s.values` | x_0 … x_n (one period for a cycle); ints, or Fractions where the object is not integral |
| `s.parity` | p_t = 1 where the step was (a·x + k)/2, 0 where it was x/2 |
| `s.logs` | log2 of each value |
| `s.n`, `s.odd`, `s.odd_times` | steps, odd steps, their dates |
| `s.a`, `s.k`, `s.step(x)` | the object's own map (3, 1 for Collatz); `step` returns None on a non-integer |
| `s.local_minima()` | m of an m-cycle |

Write it as the argument reads. If the argument uses 3x+1 literally, write that; the mirror row then shows whether the
+1 does any work. Don't branch on `s.family`.

## Read the result

The script runs the test on 16 real 3n+1 stretches (256-bit starts, 600 steps) and on 16 of each fake:

| Fake | What it is |
|---|---|
| shuffled | the real parity steps in random order, from the same start |
| rearranged | real blocks of about √n steps, reordered |
| synthetic | random steps with the real odd-step density |
| broken-link | genuine pieces chained with an off-by-one jump every √n steps |
| rational | a cycle of the 3n+1 formulas whose start is a fraction |
| mirror | the 3n−1 map (3n+1 on negative numbers), with real cycles through 1, 5, 17 |
| other-rule | 3n+k maps with real nontrivial cycles |

A number "passes" when it falls inside the range of the real values. A fake family passes at 8 of 16.

- **DEAD**: some fake passes. The test cannot tell 3n+1 apart from it, so it cannot be what excludes a counterexample.
  Record that instead of starting the route, or change the test to use what the fake lacks (every exact step,
  integrality, the sign of the +1).
- **SURVIVES**: no fake passes. That is necessary, not sufficient.
- A test that rejects most real stretches is fine when it describes only a counterexample; read the rows as "this fake
  has the property too".

## Bound the gain

`maxgain` asks for the most the route could ever gain, in the same units as the remaining gap: one number
(`--gain`), or a formula in one parameter (`--gain-expr "0.5*d**2" --over d=0:0.01`, which takes its maximum), times
`--uses` if the gain can be applied repeatedly. Below 1% of the gap it says DEAD. On 19 December the lead's chosen
route could gain at most 9.3e-11 against a gap of 0.01743: 5e-9 of the gap.

## Record it

Put the command, the verdict and the fakes that passed in the route's decision item (see "Choosing and switching
routes" in AGENTS.md). `python3 -I -B tools/kill_test.py history` replays the calibration: the 11 killed routes are
flagged, and three tests that survived review are not.
