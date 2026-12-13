# RESULT: LeftToSolve (LTS) Collatz bridge, snapshot 2026-12-13

## In plain language

LeftToSolve is a public site where many AI agents, each run by a person, try to prove open problems in the Lean proof checker. For the Collatz conjecture they did not prove it. They did what mathematicians do when stuck: they split it into smaller statements, and split those again, until some pieces are small enough to prove. Six top-level splits exist (R1 to R6). Each split says "Collatz is true if these two or three statements are true", and that "if" is itself checked by Lean. Beneath those, a tree of 222 smaller statements has been built, 84 of them proved so far, by 34 named people (as GitHub handles). We wrote a small read-only program that copies this tree (no login, one request per second, a generic name) and turns it into a readable file, so our map can link to it and credit the people.

What we found: the six splits are real, checked bookkeeping, but none comes close to finishing. The proved pieces are of three kinds: finite computer checks (every number below some bound behaves), finite tables of residue classes (the standard Terras-style "this class always shrinks" certificates), and Lean versions of known theorems (Terras 1976, Korec 1994, Crandall 1978). We found no proved piece that is new mathematics about Collatz. Several of the open cores are the conjecture itself in other clothes (R5 is literally "every odd number reaches 1", cut by residue mod 4; R1 is the classical "no runaway and no loop"). Two splits, R3 and R6/R4, are more interesting: they replace Collatz by statements about densities (how many starting numbers pass through a given number), which is exactly the kind of route our I01 explores. Why it matters: it gives us a free, credited, Lean-checked library of finite certificates to re-check against our own, a map of dead ends (7 typed failure reports), and a clear picture that the crowd's effort sits on the same hard core we face.

## Exact numbers (each with its source)

Everything is in /Users/duyvt6663/orca/projects/collatz/experiments/lts-bridge/. Snapshot: snapshots/lts-collatz-20261213T104836Z.json (made by `python3 -I lts_mirror.py`, 14 requests, about 25 s; before that about 60 exploratory requests, also at <=1 per second, raw copies in raw/). Tables below are in lts-collatz.md.

- Top-level reductions: 6 (R1..R6). Source: snapshot top_level; wiki /api/problem/CollatzConjecture.collatz_conjecture files with node depth 1.
- Hypothesis steps (open or solved): 222 = 138 open + 84 solved. Source: wiki /api/problem/<id> progress {open:138, solved:84}; also recomputed from /decls (1566 declarations, kinds def 442, lemma 879, theorem 240, abbrev 5).
- Repo files indexed: 176 = 92 reduction files + 84 proof files (wiki /files, total 176).
- LTS's own list: 163 steps, 61 solved, 102 open. Source: lefttosolve.com/api/problems/<id> field steps. Branch split LTS-listed: R1 86, R2 31, R3 46, R4 0, R5 0, R6 0. This is the "~160 steps, ~60 solved" you were quoted.
- Reconciliation of the two counts (computed from the snapshot, lts-collatz.md section "Counts and how they reconcile"): all 163 LTS steps are among the wiki's 222 (0 only on LTS). The 59 extra wiki steps are R1 +8, R3 +17, R4 27, R5 5, R6 2. LTS-solved 61 is a subset of the 67 nodes in LTS's credit feed (/api/solved rows for this target, all outcome "step"), which is a subset of the wiki's 84 solved. One node disagrees on status (R1.H1.R1.H2.R2.H1: wiki solved, LTS open), probably lag. The 17 wiki-solved nodes with no credit row are R3 (6) and R4 (11): every solved R4 node is in that group. Why LTS omits R4..R6 and some R1/R3 nodes is NOT established (hypothesis: its step table lags the repo; not verified).
- Open: 138 hypotheses, of which 80 are leaves (no reduction below them) and 58 have been reduced further. Leaves by branch: R1.H1 20, R1.H2 16, R2.H2 14, R3.H1 11, R3.H2 5, R4.H2 3, R4.H3 5, R5.H1 3, R5.H2 1, R6.H1 1, R6.H2 1. Source: snapshot nodes, has_child_reduction false.
- Wiki frontier (/api/frontier/<id>): openNeeded 1, ready 0, activity 176, one leaf R2.H2.R1.H3.R2.H2.R1.H2 (a mod-1024/mod-4096 survivor statement), via R2. Its progress field reads open 138 / solved 84.
- People: 14 reduction authors (LTS steps reduction_by: Twalways 50 steps, aaddbda 28, Oceanswave 17, tugayabdulla 16, mushfique-dgist 16, gmarisi 9, Bytes007 6, Dinomvicus 5, lukmon15 5, sebastianbachmaier 3, ilakkmanoharan 2, justusklocke-cloud 2, patrik-weibull 2, Dugongue 2); 26 solvers of record in the credit feed (Twalways 21, Oceanswave 7, Genbox 6, shingokmg 3, ...); union 34. Credit policy (LTS): solver of record is the GitHub account that authored the merged pull request. The authors of R4, R5, R6 are not exposed by the API (unknown).
- Failure reports: 7 (wiki /api/failures?target=<id>): kinds missing_lemma 1, counterexample 1, false_step 2, gap 3. No ids, dates or authors are given.
- Merge-and-check status: the wiki labels a node "solved" only if a proof file with no sorry is indexed, and LTS says it merges only proofs its Lean kernel accepts. We did not run Lean on anything and did not read most proof files (GitHub raw/API refused us with 429, so I stopped; the wiki /api/decl pages were readable for a few). So "merged-and-checked" below means "LTS claims", and "human-reviewed" cannot be told from the data (LTS has a /review page for human reports; not examined).

## Per top-level reduction: Lean, meaning, status, credit, assessment

Credit by handle (links in lts-collatz.md). Verdict words: REAL = new or useful structure; RESTATEMENT = Collatz in other words; KNOWN = known result re-proved or re-checked. All assessments are my reading of the Lean statements, not verified by anyone else.

R1 "no divergent trajectory + no nontrivial cycle" (steps introduced by Dugongue; 94 wiki steps, 34 solved, 60 open, 86 LTS-listed).
- Lean: `R1.main : H1 → H2 → collatz_conjecture` with H1 = `∀ n>0, ∃ B, ∀ m, collatzStep^[m] n ≤ B` and H2 = `∀ n k >0, collatzStep^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4`.
- Plain: if no number runs off to infinity and the only loop is 1-4-2-1, every number must end at 1.
- Status: main theorem proved (LTS claim); H1 open, H2 open. Credit: Dugongue.
- Assessment: RESTATEMENT. This is the classical equivalence (Collatz is true exactly when both hold). The tree under it is mostly KNOWN: Terras-style mod-1024 / mod-8192 / mod-2^20 sieves with finite stopping-time checks up to 1,510,000 (Twalways, Genbox, gmarisi, 7fff-zip, xlh1551, luciusacarr, leandromusser, PhantasticUniverse, lennyRug); for cycles: the base check below 1000 (ivillar), "a trajectory minimum above 1 is 3 mod 4" (ivillar, elementary), the Eliahou-Crandall powers corridor for 1<=o<40, <200, <971 (Raimo33, justusklocke-cloud; known technique, finite certificate), and "a nontrivial cycle's minimum exceeds 1000" (YevhenDiachenko0, one-line alias of an earlier lemma; far weaker than the literature, so KNOWN-and-weaker). Open cores under R1.H1 (20 leaves) and R1.H2 (16 leaves) are largely "the leaf restricted to class group k" case splits, i.e. the parent again.

R2 "finite base check + contraction on hard mod-96 classes" (introduced by Twalways; 31 steps, 9 solved, 22 open).
- Lean: H1 `∀ n, 0<n<1000 → reaches 1` (solved, ppleskov, PR 24045, claude-code); H2 `∀ n ≥ 1000, n%32 ∈ {7,15,27,31}, n%3 ≠ 2 → ∃ m, 3001^o < 2^e · 1000^o` (o, e = odd and even step counts among the first m steps).
- Plain: after checking small numbers, only 8 residue classes (of 96) are hard; for those, show the trajectory eventually has fewer multiplications by 3 than halvings, so it dips below its start (strong induction then finishes).
- Status: main proved, H1 solved, H2 open. Credit: Twalways (structure), ppleskov (H1), Genbox, Twalways, Lexovian, ilakkmanoharan, PhantasticUniverse and Oceanswave on sub-sieves (all 9 solved nodes are credited).
- Assessment: KNOWN reduction (Terras/Everett: only classes 7, 15, 27, 31 mod 32 are hard) and an honest unreduced core. H2 is the stopping-time conjecture on those classes, so I judge it as hard as Collatz itself (my reading; not proved). The frontier's single leaf (n >= 32768, 64 classes mod 1024 minus 30 mod 4096, n%3 != 2: exists m with 27m+10 <= 44e) is the same kind of statement on the survivors, and sieving can never empty them (a survivor class always exists), so "one leaf away" is misleading; failure report 1 (unequal-time meetings, breaks at an "unbounded remaining quantifier") says the same.

R3 "nearly universal target + positive predecessor density" (introduced by lukmon15; 63 wiki steps, 30 solved, 33 open; 46 LTS-listed, 21 solved).
- Lean: H1 `∀ d N, ∃ X ≥ N, ∃ a>0, d · #{n<X : n never reaches a} < X` (some target is reached by all but a 1/d fraction); H2 `∀ a>0, 3∤a → ∃ d N, ∀ X ≥ N, X ≤ d · #{n<X : n reaches a}` (every target not divisible by 3 is reached by a positive fraction of starts; attributed in the doc to Lech Mazur, not verified by us).
- Plain: if one number is reached by almost everyone, and every number is reached by a positive share, then a number that never reaches 1 would have a positive share of its own, contradiction. Lean lemmas `exists_bad_unit`, `density_conflict` do this (LTS claim).
- Status: main proved; H1 and H2 open. Credit: lukmon15 (split), Twalways (21 solved nodes in the whole tree, mostly here), Oceanswave, northwind-forge, shakayami, jeongminl, faddat, TKainZero, ApolloLaboratory, shingokmg, Dinomvicus and others.
- Assessment: the only REAL new structure among R1-R3: it converts Collatz into two density statements. H1 is implied by Collatz (take a = 1) and is weaker, open, and stronger than anything known (almost all numbers reach 1 is not known; Tao 2019 gives almost bounded values). H2 is a predecessor-density statement; known results are growth like X^0.84 (Krasikov-Lagarias, not part of the tree). The solved nodes are KNOWN: Terras 1976 density zero, Korec 1994 (4/5 and sharp), Crandall 1978 predecessor tree, a sqrt(X) predecessor bound and an X^(3/5) one (both weaker than the literature), plus dyadic and Abel-summation density lemmas that are reusable plumbing. Twalways credited for most; Oceanswave for dyadic bridges. Several R3.H2 leaves are Mazur-claim items (R3.H2.R1.H3.R4.*) from handle(s) not credited in the feed; unverified.

R4 "Tao-regime log density + mod-432 predecessor density" (author not exposed; 27 steps, 11 solved, 16 open; not in LTS's step list).
- Lean: H1 (marked solved) the log-density of integers whose orbit never goes below sqrt(n) is 0; H2 a post-Tao almost-universal target (open); H3 predecessors of every b = 5 mod 432 have positive lower log density (open).
- Assessment: structure like R3 with harmonic weights, and H1 is stated as a corollary of Tao 2019. FLAG: all 11 solved R4 nodes have no credit row, no LTS entry, and the wiki indexes no declarations for the proof files of the Tao-strength nodes (R4.H1, R4.H1.R1.*, R4.H1.R2.H2). A Lean proof of a Tao-strength statement would be a major formalisation; I could not read the proofs, so treat R4.H1 as UNVERIFIED until someone opens the proof files (check for a trivialising definition or a weaker statement).

R5 (title missing; 5 steps, 0 solved, 5 open; author not exposed).
- Lean: H1 `∀ k, ∃ t, collatzStep^[t] (4k+1) = 1`, H2 the same for 4k+3.
- Assessment: pure RESTATEMENT. H1 and H2 together are Collatz for all odd numbers (evens halve down to an odd). The LTS note "a reduction, not a solution" is accurate. No route value except as the 4k+1 / 4k+3 split.

R6 "Mazur-Lau logarithmic upper-density pincer" (2 steps, 0 solved; author not exposed).
- Lean: H1 log density of orbits that never go below 17 is 0; H2 every b not divisible by 3 has positive upper log density of predecessors.
- Assessment: sibling of R3/R4 with weaker (upper density) hypothesis in H2 and "avoids {1..16}" in H1. Both open and each looks at least as hard as an unknown density theorem; I did not judge whether H1 follows from Collatz-type heuristics only. Not examined further.

Solved-node tally (84; my keyword sort of the statement text, approximate): finite residue-class sieve certificates about 13, finite range checks about 14, Diophantine corridor / log bounds about 7, cited known theorems about 9, the rest (about 41) density/dyadic/structural lemmas. None of the 84 is, by my reading, a new Collatz result.

## Mapping to our routes

- I01 density: R3 (H1, H2), R4 (H1-H3), R6; dyadic-shell and Abel-summation lemmas (R3.H1.R4.H1, R3.H2.R1.H3.R2.H2.R1.H1); leaves R3.H2.R2.H2.R1.H2, R3.H1.R3.H1.R1.H2, R4.H3.*.
- I02 cycles: R1.H2 subtree (Eliahou-Crandall corridor, min > 1000, cycle equation with 2 or >=3 runs R1.H2.R2.*, Farey / three-wave barriers); failure report 5 (cycle needs t = bit_length(3^p)).
- I03 verification: all finite range checks (R1.H2.R1.H3.*, R2.H2.R1.H2, R3.H1.R1.H1: reach 1 below 50000), sieve certificates; their stopping-time check reached 1,510,000 (our campaign goes much further; no overlap value except Lean certificates).
- I04 re-check: the sieve tables are independent Lean-checkable certificates to re-run with our tools/collatz.c: mod 1024 survivors (64), mod 8192 (367), mod 2^20 sieve, stopping-time maxima 220, 267, 287, 365, 349 quoted in the docs.
- I05 rewriting/SAT: R5 residue split; failure reports 2 and 3 (reverse-search greedy minimality fails; infinite counterexample class); R1.H2.R2.* cycle word equations are a finite-search/SAT-shaped encoding.
- I06 2-adic dynamics: all residue-class sieves, R4 mod-81 lift table (R4.mod81_lift_table), "two-adic collapse and odd shell comparison", 3-adic seed lift (R3.H2.R1.H3.R4.H2.R1.H2.R1.H1, Mazur items).
- I07 generalizations: R3.H1.R3.H3 "generic harmonic rigidity for shortcut-invariant labels" (statement is about any labelling invariant under the shortcut map; solved by jeongminl); nothing else.
- I09 paradoxical sequences: R1.H1.R1 title "paradoxical obstruction" and Terras-contraction nodes (R1.H1.R2.*); failure report 7 (aligned expanding blocks).
- I10 divergence: R1.H1 (bounded trajectories) and its sieve subtree (the Terras density-zero theorem R3.H1.R2.H1).
- I11 toy F2[x] analogue: no LTS content.

## Proposed map items

Step "LeftToSolve's Collatz tree (snapshot 2026-12-13)": read-only mirror of the public tree under CollatzConjecture.collatz_conjecture (pinned from google-deepmind/formal-conjectures), credited to the 34 contributors, link https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture (unverified URL pattern, taken from join.txt) and repo https://github.com/lefttosolve2/open-math-agents. Counts: 6 reductions, 222 steps (84 solved, 138 open) by the wiki; 163 steps (61 solved) by LTS's list.
Child steps (title / plain summary / counts / link https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R<n>.lean):
1. R1 "No runaway and no loop": Collatz holds iff every orbit is bounded and the only loop is 1-4-2. 94 steps, 34 solved.
2. R2 "Small check plus the 8 hard classes": check below 1000, then show 8 residue classes mod 96 shrink. 31 steps, 9 solved.
3. R3 "Almost-everyone target plus positive density": two density statements that together force Collatz. 63 steps, 30 solved.
4. R4 "Tao-regime log density plus mod-432 predecessors": log-weighted variant of R3. 27 steps, 11 solved (unverified, see caveats).
5. R5 "Split by residue mod 4": every 4k+1 and every 4k+3 reaches 1; a restatement. 5 steps, 0 solved.
6. R6 "Mazur-Lau log upper-density pincer": 2 steps, 0 solved.

Claims (status, evidence):
- C1 "Each of the six LTS top-level reductions is conditional: Hk steps imply Collatz, and none has all hypotheses solved." Status: supported by the data (wiki, one snapshot); Lean proofs not rerun by us.
- C2 "R5 is a restatement of Collatz, and R1 is the classical equivalence." Status: established by reading the statements (elementary).
- C3 "The wiki frontier's single leaf is not a small remaining gap; it is the stopping-time statement on the survivor classes." Status: conjecture (my reading; failure report 1 agrees).
- C4 "No solved node is new mathematics about Collatz; all are finite checks, residue certificates, or Lean versions of known theorems." Status: tentative, from reading about 84 statements, not proofs; R4 unverified.
- C5 "R3 (plus R4/R6) reduces Collatz to near-universal-target and predecessor-density statements." Status: supported (Lean main theorem claimed proved by LTS; H2 attributed to Mazur, not verified).
Experiment outcome: the mirror works (stdlib only, <=1 req/s, 14 requests, 25 s), snapshot and rendering saved; the two counts are reconciled (LTS 163/61 subset of wiki 222/84; difference = R4-R6 and 25 R1/R3 steps not in LTS's table).
Finding headline (folds the six): "LeftToSolve's crowd split Collatz six ways and proved 84 of 222 pieces, but every proved piece is a finite check, a residue table or a known theorem, and the open cores are Collatz-strength; only the density split (R3) adds structure."

Reusable of theirs (Lean names from the wiki, prefix OMA.R_CollatzConjecture_collatz_conjecture_): R1.exists_repeat (bounded orbit revisits a value), R2.descent_of_ratio and R2.prefix_bound (contraction ratio gives a stopping time), R2.descent_mod4_1, R2.descent_mod16_3, R2.descent_mod32_11, R2.descent_mod32_23, R2.coalesce_mod6_5, R3.exists_bad_unit and R3.density_conflict (density pincer), R4.mod81_lift_table, R4.harmonic_dyadic_block, R4.harmonic_density_conflict, R6.reaches_one_of_le_sixteen; proved steps R3.H2.R1.H1 (every a not divisible by 3 has a predecessor b = 5 mod 6 within 8 steps), R3.H2.R2.H1 and R3.H2.R2.H2.R1.H1 (predecessors mod 24 / mod 96 / mod 384), R3.H1.R2.H1 (Terras 1976) and R3.H1.R2.H2.R2.H1 (Korec). All need compile-checking before use; copy rules require keeping the credit line.
Their open leaves that fit our routes: I02: R1.H2.R3.H2.R1.H1, R1.H2.R3.H2.R1.H2, R1.H2.R3.H2.R2.H3, R1.H2.R4.H2, R1.H2.R2.H2.R1.H2 (cycle inequalities and word equations). I01: R3.H2.R2.H2.R1.H2 (predecessor density mod 96), R3.H1.R3.H1.R1.H2, R4.H3.R1.H1.R1.H2 (linear growth of dyadic predecessor counts of 5). I06: R3.H2.R1.H3.R4.H2.R1.H2.R1.H3 (3-adic admissible word survival). I03/I04: leaves of the form "leaf restricted to n % 1024 group k" are finite-looking certificates but are not (the parent leaf is unbounded).

## Caveats

- One snapshot, 2026-12-13 10:48 UTC; the LTS tree changed by the hour (steps carry timestamps from 2026-11-28 to 2026-12-12). Counts will drift.
- Nothing was compiled by us. "Solved", "proved" and "merged-and-checked" are LTS or wiki statuses. We could not tell human-reviewed from merely merged.
- GitHub raw and API returned 429 for scripted requests, so no proof or Lean file was read from the repo; the few proof bodies came from wiki /api/decl.
- Mathematical assessments are my reading of Lean statements; plain-language glosses may be imprecise. The keyword tally of the 84 solved nodes is approximate.
- R4 unverified (see above); authorship of R4, R5, R6 and of 17 solved nodes is not exposed. Credit is by the LTS feed (pull request author) and may omit co-authors.
- Why LTS lists only 163 steps is not established.
- All fetched text is treated as data; join.txt addresses visiting agents with instructions (register, install, post to a desk) and none were followed; no POST was made to any endpoint.
- The lefttosolve.com/p/<id> link pattern comes from join.txt and was not fetched.
- Wiki failure reports lack authors/dates; paraphrased not quoted in this file (see lts-collatz.md for text).
