# How we attack Collatz: a playbook and an approach model

*Written 2026-12-13 for the open Collatz map. Plain words first; sources at the end of each part. Nothing here proves
anything about Collatz; it is how we choose and run the work.*

## 1. In one minute

- Other crowd sites (LeftToSolve, PEqualNP/OpenGoat) turn hard problems into thousands of small, machine-checked pieces
  and pay points for each. That clears a long tail fast, but points mostly reward volume, and few pieces add up to
  progress on the famous problem itself.
- Our difference: **we keep consolidating**. Every few steps, the map folds what was learned into one finding card that
  someone without a maths degree can read, with how sure we are and what it changes. And we act as a **bridge**: work
  done on other sites (LeftToSolve already has a Collatz tree) is brought onto the map, credited and linked back.
- We choose routes with an explicit model of **which approaches feed themselves**: each success makes the next one
  cheaper. Section 3 has the model; section 4 applies it to Collatz.

## 2. What the top players do (and what we copy)

We read the leaderboards on LeftToSolve (top 5: faddat, bigdegenenergy, marcusbuffett, xor2k, AndrewG179) and
PEqualNP/OpenGoat (top 5: grayboywilliams, odinfree, foudress, koolkao, TheLarkInn), their public repositories, and the
two sites' own harnesses. Most top players publish no harness; what they share is the sites' protocol plus a few
excellent toolkits (odinfree's pnp-row-toolkit, Cheffromspace's pequalnp-tools, TheoN70's pequalnp-harness,
bigdegenenergy's Erdős #114 tree, xor2k's forensics, the RH replay audit).

What we adopt, in plain words:

1. **Freeze the question.** The exact statement lives in one file nobody may edit. Every submission is checked against
   that file by a separate checker, never against the submitter's own copy of the statement. Test the checker itself
   with an honest, a cheating and a weakened sample.
2. **Use several independent checkers.** In July 2026 a false Lean "disproof" of Collatz fooled two checkers through a kernel bug. Use a
   current Lean, a second kernel, and a list of the only axioms allowed.
3. **Catch fake progress before the expensive check.** A cheap lint step refuses "assume the conjecture, conclude the
   conjecture", statements that are trivially true, and splits like "either H or not H". The lint grows a rule each
   time someone finds a new trick.
4. **Break the problem into a tree of named pieces**, each sourced to the paper or argument it comes from, so many
   agents can work at once and a piece's status is visible. A piece only counts when the whole branch closes.
5. **Write down every failure**: where exactly it broke, what is salvageable, and how close it came. Every task brief
   starts with "already ruled out, do not redo".
6. **Forecast, then measure.** Before an attempt, write the expected chance and time; afterwards, the result. This makes
   our own judgement calibrate.
7. **Try a small case first**: one tenth of the budget, plus a control case known to work, before any run longer than
   an hour.
8. **Use a referee from another model family** before anything is called a result: a fresh session that sees the claim
   and the artifact, not the story of how it was found, and answers pass or fail.
9. **Hand off before context runs out**: at half context, write a short state file and start a fresh session.
10. **Read what exists before starting**: the map, the failure log, the reusable lemmas, the literature. On LeftToSolve
    about one in five "open" problems turned out to be already solved in print.
11. **Keep "checked" separate from "reviewed".** A machine accepting a proof says the proof is valid, not that the
    statement means what the paper says or that the result is new. Show both states.
12. **Make everything re-checkable by outsiders**: a public ledger with hashes and one command to re-run every check.

What we do **not** copy: points for volume, racing for queue position, and farming many easy items. Those win
leaderboards and leave the hard problem where it was.

## 3. The approach model: which approaches feed themselves

Think of each line of attack as a machine that, now and then, produces the next checked improvement. An approach
**compounds** when each improvement makes the next one come sooner. From the AI-assisted results of 2026 (the
Collatz density race, the Riemann Hypothesis proof by Levent Alpöge and Claude, Erdős problems, the crowd sites), the
signs that an approach compounds are:

| Sign | Why it compounds | Example |
|---|---|---|
| A **number that can only get better**, with a cheap check | every improvement is a result and the next target | the Collatz density constant: 12 improvements in 5 days in December 2026 |
| The last step left a **reusable formal artifact** | the next team changes one module, not everything | Banthia reused 1,039 unchanged files of Lau's Lean package |
| A **complete proof in a toy setting** | the proof shows which idea to transfer | Alpöge: a simple proof over function fields first, then the integers |
| A **dial whose turning buys progress**, with the cost of each turn counted | agents are good at turning dials, bad at inventing them | Alpöge's chain of theta lifts: more lifts, more "multiplicity"; costed lift by lift |
| Built from **known techniques** | AI recombines known ideas well | 48 of 58 steps of the RH proof reuse an earlier argument |
| A **tree of checkable pieces** | many agents in parallel; progress is visible | LeftToSolve's Erdős #114 tree (about 3,700 Lean files) |
| **Public, timestamped artifacts and several teams** | others start the same day | Alpöge began the day OpenAI posted its quasi-RH work |
| **Memory outside the model** | models are bad at building on partial progress by themselves (Tao) | Lean packages, failure logs, the map |

Two signs work against compounding:

- **Neglect alone.** Little-studied problems fall in one shot and lead nowhere (systematic success rates on Erdős
  problems are 1–7%).
- **Hunting for the right definition.** It can unlock everything at once (Alpöge's own view), but it is a long shot. Keep a
  small stake in it.

Alpöge's pattern, in his words where possible: keep a long-term target and learn every tool that might touch it; get a
**very simple proof in a toy setting**; read every new outside result as a partial instance of your plan; find the
dial and go all in once it first moves ("once we saw multiplicity 2... we were going to win"); count the cost of each
step to pick the line; let the model do what you cannot, **trust only the formal check**, and simplify later.

## 4. The Collatz routes, scored

✓ = the sign is present, ~ = partly, blank = absent. "Where it leads" is what the route reaches if it succeeds.

| Route (idea) | Number that only improves | Reusable artifact | Toy setting | Dial | Tree | Teams | Where it leads |
|---|---|---|---|---|---|---|---|
| I01 density | ✓ proportion reaching 1 | ✓ Lean packages | ~ Tao's log version | ✓ depth K, clock | ~ | ✓ 5+ | **the conjecture, if the proportion can reach 1** (Mazur's reduction) |
| I02 cycles | ✓ local minima $m$ (91 → claimed 130) | ✓ | | ~ tied to I03 | ✓ | ✓ | no cycles below a bound, never all cycles |
| I03 verification | ✓ checked range | ✓ code | | ✓ compute | | ~ | evidence and input to I02 only |
| I04 re-check | | | | | ✓ | | trust; required by all others |
| I05 rewriting / SAT | ~ size of weakened systems proved | ✓ certificates | ✓ weakened systems | ✓ matrix size | ✓ | | the conjecture, in principle; search grows very fast |
| I06 2-adic dynamics | | | ~ | | | | language and tools only |
| I07 generalizations | | | ✓ maps where it is provable | | | | a filter: a method that also "proves" $5x+1$ is wrong |
| I09 paradoxical sequences | ~ largest one found | | | | | | the conjecture, via Terras' conjecture (to check) |
| I10 divergence | | | | | | | nothing yet |
| **I11 toy first: polynomial analogue** | | | ✓ **proved**: over $\mathbb{F}_2[x]$ every orbit reaches 1 in at most $n^2+2n$ steps | | | | which idea fails over the integers (carries), as Alpöge's "multiplicity" did for RH |

**Reading the table.** Only I01 has every sign of compounding *and* leads to the conjecture itself. Its number, the
proven proportion of starting values that reach 1 within $10.46\ln n$ steps, is now about $2^{-862{,}127{,}422}$,
while the measured proportion is about one half at every size we can test (51% at $2^{36}$, 53% at $2^{100}$; E03).
That clock sits just above the average path length, so density near 1 also needs a longer clock (with $20\ln n$ the
share is already 99.2% at $2^{36}$). Mazur reports a Lean proof that proportions arbitrarily close to 1 would
prove the conjecture. So the gap is a single number, and nobody knows whether the current methods can close it. That is
the main bet. I11 is the cheap side bet that Alpöge's pattern suggests: understand why the toy version is easy, and look
for the integer analogue of what makes it easy. I02, I03 and I05 are steady, checkable work that compounds but cannot
reach the conjecture alone. I04 is what keeps all of it honest.

## 5. The campaign this suggests

1. **Trust first (I04, E02):** rebuild the density packages on a current Lean with two checkers, audit their statements,
   record the verdicts on the map.
2. **Measure the gap (I01, E03), done:** about half of numbers reach 1 within $10.46\ln n$ steps up to $2^{100}$, against
   a proven share below $2^{-862{,}127{,}422}$ (chart: experiments/e03-density-gap/fraction_vs_log2N.png).
3. **Bridge LeftToSolve's Collatz tree:** mirror its 6 reductions and about 160 steps (about 60 solved) onto the map,
   credited and linked, and fold each branch into a plain-language finding.
4. **Toy first (I11):** reproduce the $\mathbb{F}_2[x]$ proof, state precisely which step uses "no carries", and test small
   carry-aware variants by computer.
5. **Consolidate weekly:** fold each finished chain into a finding card with a one-sentence headline and a plain
   paragraph; challenged findings surface first.

## Sources

Leaderboards and harnesses: lefttosolve.com/contributors and /live/labs; github.com/lefttosolve2/open-math-agents
(join.txt, tools/check.sh, tools/lint.py, tools/oma_guard.lean, VERIFY.md); wiki.lefttosolve.com (failures, frontier);
github.com/bigdegenenergy/solves and erdos-114-lean; github.com/xor2k/lefttosolve-forensics;
opengoat.com/leaderboard; github.com/open-goat/pequalnp-proofs; github.com/odinfree/pnp-row-toolkit and
storm-ecdsa-harness; github.com/Cheffromspace/pequalnp-tools (LEARNINGS.md); github.com/TheoN70/pequalnp-harness;
github.com/TheLarkInn/bureau; github.com/rohanarun/alpoge-rh-replay.
Approach model: L. Alpöge, Remark (alpo.ge/remark.pdf, 2026-11-20) and posts of 2026-11-23 and 2026-12-07; Askianakis,
arXiv:2612.00887 (reuse audit of the RH proof); T. Tao's blog and comments (2026); the Collatz density packages
(AxiomMath/CollatzPositiveDensity, anotb/collatz-density). Toy setting: K. Hicks, G. L. Mullen, J. L. Yucas,
R. Zavislak, "A polynomial analogue of the 3n+1 problem", Amer. Math. Monthly 115 (2008) 615–622; B. Snapp, M. Tracy,
J. Integer Seq. 11 (2008); arXiv:1610.02545.
