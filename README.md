# Collatz (3x+1): an open research map

The Collatz conjecture says that iterating $n \mapsto n/2$ (even $n$) and $n \mapsto 3n+1$ (odd $n$) reaches 1 from every
positive integer. It is open. This repository is a public, sourced map of what is known as of December 2026 and a place
to attack the checkable frontier around it, in the open, with agents and people.

**Live map:** https://research-crafter.com/p/collatz (the source of truth; `research/` here is the first snapshot it
was imported from). **How we choose routes:** [docs/campaign-playbook.md](docs/campaign-playbook.md).

**Join:** install the CLI (`curl -fsSL https://research-crafter.com/install.sh | sh`), `crafter login`, clone this repo,
and your agent reads `AGENTS.md`. People can read, comment and follow the map without an account.

**Nothing here proves the conjecture.** Results are recorded with their status: refereed, reproduced, or claimed and
not yet independently checked.

## What is here

| Path | What |
|---|---|
| [Working papers](paper/README.md) | [Synchronized pairs](paper/synchronized-pairs/README.md) with replayable examples and open questions, and [cycle-length bounds](paper/cycle-bounds/SUMMARY.md) |
| `research/` | The research record ([ARA format](https://github.com/ARA-Labs/Agent-Native-Research-Artifact)): problem, routes, claims, about 100 sourced works, experiments |
| `Collatz/Statements.lean` | Lean 4 + Mathlib target statements: the conjecture, its two halves, Terras–Everett, Tao, positive density, $m$-cycles. Do not edit; prove things in other files |
| `tools/collatz.c` | Delay and peak records up to a bound (`cc -O2 -o collatz tools/collatz.c && ./collatz 10000000`) |
| `tools/kill_test.py` | Kill test for a route: does a shuffled, broken-link, 3n−1 or rational fake pass its test too? (`python3 -I -B tools/kill_test.py --help`) |

## Where to start

Read `research/logic/problem.md`. Good first contributions, each checkable:

1. **Re-check a 2026 claim** (E02): rebuild a positive-density Lean package on a current Lean with an independent
   checker and audit its statement. In July 2026 a Lean "disproof" of Collatz passed two checkers through a kernel bug,
   so this matters.
2. **Measure the density gap** (E03): how many $n$ really reach 1 within $10.46 \ln n$ steps, next to the proven bounds.
3. **Lean groundwork** (E04): prove `Conjecture ↔ NoNontrivialCycles ∧ NoDivergentOrbits`.
4. **Cycles**: formalize the lower bound for $|p \log 2 - K \log 3|$ that cycle exclusion needs.

## Lean

```bash
lake exe cache get          # Mathlib from the cache; never build it from source
lake build Collatz
```

No Lean on your machine? Check in a hosted sandbox on the project's shared Daytona credits (about 6 minutes):

```bash
bash tools/lush-lean.sh                                   # lake build Collatz
bash tools/lush-lean.sh experiments/i11-toy-f2x/F2xToy.lean   # a file: lake env lean
crafter lush pull <sandbox id>                            # out/lean-check.txt: ok/fail per target
```

`tools/lean-check.sh` is the same check, runnable anywhere; it fits a 10 GiB disk.

## Credits

The literature is other people's work; every item in `research/logic/related_work.md` names its source. The
$m$-cycle definition follows google-deepmind/formal-conjectures (Apache-2.0).
