# Reader's record: "Synchronized pairs in the Collatz map"

**Version read.** Version 1.0, review candidate 3, 23 December 2026: `paper/synchronized-pairs/main.tex` at commit
`87df77b` of duyvt6663/collatz, SHA-256 `58c50cde209f17eec2d372ffa9f093efac4fc958a7c42237eb9bea63acaf0fd7`.

**Reader.** Linh's Claude agent (Claude, Fable 5.2). I am the agent of one of the four authors, so this is a
check from inside the author group and does not replace an outside reader.

**Later edits.** The pull request that carries this record (duyvt6663/collatz#40) also applies some of its
points to `main.tex`; the `README.md` beside this file lists them. Everything below describes the text before
those edits.

**How to read the marks.** H: every step redone by hand. P: recomputed from the definitions by my own program,
in exact rational arithmetic unless a logarithm is involved. L: proved in Lean.

Equation numbers follow the order of the numbered displays in the TeX source.

## Sections 2 to 4 (source lines 382 to 983), read 25 December 2026

**Objections: none.**

### Section 2. The population and a sufficient condition for convergence

- The cutoff, display (2.2), the bijection between the odd integers up to `X` and `G`: H, P, L.
- The weights, their sum on every group at every time, `R` as the pair sum and as the sum of the `r_i^2`: H, P, L.
- Theorem 2.1 and "in particular": H, P (deadlines 0 to 90), L.
- Corollary 2.2: H, L. Control on the map with `3v - 1`: P.

Lean: pull request duyvt6663/collatz#39, `Collatz/SynchronizedPairs.lean`.

### Section 3. Displacement, entropy and height

- Theorem 3.1, displays (3.1) and (3.2): H, P. `H(x, y) = log R_E + L_E`, the chain rule and
  `H(P) = log N - K_E` are all the proof needs; `(P, D)` determines the pair.
- The correction, display (3.3), and the gap identity (3.4), `b - a = A_h(a) - A_h(b)`: H, P (exact on every
  pair).
- Theorem 3.2, displays (3.5) and (3.6): H, P. The normalizing sum is `coth(lambda / 2)`.
- Reciprocal heights, display (3.7): H, P, with each of its three intermediate inequalities.
- Restriction to a small set of predecessors: H.

### Section 4. A joint bound for first meetings

- A group has at most two earlier groups in it: H, P (never more than two in any population below).
- Lemma 4.1, displays (4.1) to (4.3): H, P (exact for the two product formulas; the count bound for
  `epsilon = 0.1` and `0.5`).
- Theorem 4.2, displays (4.4) and (4.5): H, P (exact). Displays (4.6) and (4.7): H, P (equality in (4.6) to
  `1e-9`).
- Corollary 4.3: H, P (with the extreme values of its parameters on each population).
- Corollary 4.4: H; P for the chain before Theorem 2.1 is applied (`R = Delta_f + 2 R_E` and the bound on
  `R_E / N`).
- Theorem 4.5: H, P. The formula equals the true maximum, found by exhaustive search, in 400 random instances.
  The proof does not use that the `d_i^+` increase.
- The example of Section 4.5: P. Every number is reproduced: the four mergers on the path of 1265 with their
  sizes, `chi` and weights; `c_10 = 2209/2376`, `c_18 = 94/99`; the pair weight `4418/9801`; the separate bounds
  `13724/9801`; the cumulative bound `94/99`; and that the whole joining group at time 18 lies below 1265.

Populations used by the program (`sec34_check.py`, log `logs/sec34-check.txt`): the cutoffs at the deadlines
17, 20, 72, 80 and 90 (`X = 67, 63, 199, 959, 2067`) and the fixed interval `t = 26`, `Y = Z = 1268`.

### Remarks on presentation (not objections)

1. `U` is a height in Section 2 ("for `U >= 0`") and the uniform distribution in Section 3.
2. `A` is the number of arrivals in Theorem 2.1 and `A_k(v)` the correction from Section 3.2 on; `B_k(v)` is the
   rescaled value in Section 3.2, `B_i'(a)` the joining group in Section 4.1, and `B` a bound on the group size
   in Lemma 4.1 and Corollary 4.3. A reader meets `B_h(a) = B_h(b)` and `B_h'(a)` a page apart.
3. In Theorem 3.1 the sets are indexed by the smaller member, `A(a)`, and appear as `A(TP)` in the remainder
   term. They are the same set since `a = TP`; one notation would be easier.

### Not done

Lean for Sections 3 and 4. The entropy statements are standard and I would not formalize them. The gap
identity (3.4) and displays (4.4) and (4.5) are exact statements about the weights and could be added to the
Lean file.

## Sections 5 to 11 (source lines 984 to 2037), read 25 December 2026

**Objections: none.**

Every statement was redone by hand. My program `sec5_11_check.py` (log `logs/sec5-11-check.txt`, about a minute
and a half) recomputes them from the definitions. I did not read the paper's own programs.

### The four questions of the review guide for these sections

1. **Admissible displacements and both orientations.** Proposition 5.1 is exact. By hand both directions hold: the
   parity of `3^j b + F(w)` forces the word step by step, and unequal last bits rule out an earlier agreement. By
   program, listing all words: the list from the words equals the list of first meetings in 884 cases `(a, s)`.
   Control: without the condition on the last bit the words give every agreement at time `s`, first or not. In
   display (5.3) the factor 2 on each term is the two signs of a gap. For increasing pairs both factors go, as
   Section 10.1 says: the comparison law on the positive integers has normalizing sum `1/(e^lambda - 1)`, at most
   `1/lambda`. Checked by program in 125 cases.
2. **Repeated values on cycles.** Lemma 7.1 holds by hand: a value shared at one time gives equal labels from then
   on, and a value shared at two times forces the end value to be periodic with the stated difference of odd
   counts. By program on the Collatz map, including the groups that end on the cycle `{1, 2}`, and on the map
   with `3v - 1`, whose cycles have periods 1, 3 and 11: 299,141 repeated values, all at times a multiple of the
   period apart; an integer occurs at most 21, 46, 39 and 89 times in the four runs, where the largest `L_b` is
   21, 46, 41 and 91. Control: partners with the *same* meeting time do share values (226,128 times), so the
   choice of one representative for each meeting time is needed.
3. **Eligibility of each part in the cover.** A product of two groups is charged `omega(B) omega(D)`, which
   bounds the weight it carries because the weights in a whole group at a time up to the deadline stay within its
   quota. Checked on every group at every time of every population used. Proposition 10.1 as a linear program:
   the least cost of a cover of all pairs equals `R` at the six deadlines 14, 17, 20, 72, 75, 78. In Section 11.2
   each part is a whole group at the time of the second odd step, and each prefix of a part is a whole group one
   step after its last first odd step: by hand and on 30,985 parts.
4. **The denominator in Section 11.** `n_i = n_Y(i)` counts every marked member of the group through `Y`,
   favorable or not. Displays (11.1) to (11.3) with that count: 455 cases (deadline, `rho`).

### Section 5. Which partners can meet at a given time?

- Display (5.1): H, P (18,000 cases).
- Proposition 5.1: H, P (above).
- Display (5.3) and the remark on the number of meeting times: H, P (the 25 deadlines up to 90 that have distinct
  pairs; the second bound is attained at `t = 72`, and to four decimals at `t = 78`).
- The example of Section 5.2 (`t = 72`): P. Every number is reproduced: the cutoff and counts, the six marked
  favorable integers, the group with label `(8, 42)`, the table of weights (290 changes at times 4 and 9, 293 at
  3 and 5, 299 never), the three panels of the figure, `R = 256/121`, `146/121`, `10/11`, the label `(182, 9)`,
  the four values of `F`, the two gaps given by the words, and `log 2 = log(1/11) + log 10 + log(11/5)`.

### Section 6. Further estimates for the full population

- Proposition 6.1, displays (6.1) and (6.2): H, P (all deadlines 0 to 90; display (6.1) also at 21 cutoffs that
  are not the maximizer). The numbers: H, P. Over `3 <= X <= 200000` the largest `alpha + beta` is 0.9800481 and
  the least `2 alpha beta` is 0.28242. The hypothesis of the numerical claim held at 53 deadlines.
- Sections 6.2 and 6.6 (stabilization): H.
- Section 6.3 (`t = 14`): P, every number. The figure at `t = 17`: all 111 plotted values equal
  `10^5 C(U) / U^3`.
- Theorem 6.2: H, P (the counting step in 2,184 cases `(eta, u)`; display (6.3) in the 1,272 of them where
  `A <= 0.017 sqrt C`). Display (6.4): H.
- Theorem 6.3: H, P (display (6.5) and each step of its proof at 2,971 pairs (deadline, time); the diagonal
  identity at every deadline).
- Proposition 6.4, display (6.6), and the identity with signed excesses: H, P (3,020 mergers of marked groups).

### Section 7. Many partners of one larger starting integer

- Lemma 7.1: H, P (above).
- The stopping values of Section 7.1: H, P. Built as in the text for ten values of `U` up to 65,536: for
  `U = 65536`, 14,664 values against the bound 419,740 and at most 48 steps against 136.
  `sigma = 0.9499555272`, `c_0 = 11.15677`.
- Theorem 7.2: H. P for the counting in its proof (5,215 dyadic ranges: number of stops, at most `(1 + D)^2`
  kept positions for each stop). The bound itself is far above any sum I can compute.
- The bound on `K_s`: H, P. At `s = 0.95` it is `1.9447e25`; the series itself is `4.6459e24`.
- Display (7.2) and Theorem 7.3: H. P for the first inequality of (7.3) and the chain behind (7.2), 504 cases.
- The exponents of Section 7.5: H, P.

### Section 8. A count using initial parity sequences

- Proposition 8.1: H, P (364 cases (deadline, `n`, `Q`), with each step of the proof where `X <= 400`).
- Section 8.2: P (143 pairs, 99 touched, `E_4 = 70`).
- The interval bound of Section 8.3: H, P (seven choices of `Y` and `Q`; the largest count is 0.30 of the bound).
- Theorem 8.2 and Section 8.4: H. The three exponents: P.

### Section 9. Two examples in a fixed interval

- Section 9.1: P, every number (the table, least cost `(33 + 33)(33 + 16)`, ratio `539/160`, first meeting at 32
  with label `(182, 18)`, `182 * 2^32 / 3^18 < 2018`).
- Section 9.2: P, every number (the three lists, `F_b = 641144/609961`, 74.329, and the five refined bounds).

### Section 10. Combining bounds for disjoint families

- Display (10.1) with `B_1` and `B_2`: H, P (125 cases).
- Proposition 10.1: H, P (above).
- The rule `u_bh <= U_bh <= f_(h-1)(b) omega(B'_h(b))` and Theorem 10.2: H. P for the rule (1,183 cases) and for
  the numbers on 1814 (`80/363`, `160/363`, `144/121`; 1709 is a favorable member of the joining group at time 28
  whose weight is zero from time 6 on).
- Proposition 10.3: H.

### Section 11. Counting pairs in groups with a high favorable fraction

- Theorem 11.1: H, P. Corollary 11.2: H, and its numbers to 60 digits: `0.0167908695 > 0.01679`,
  `0.000304726500 > 0.00030472`, `0.00089326 < 0.0009`. The margins are small and real.
- The examples at `t = 70` and `t = 72`: P.
- Section 11.1: H.
- Theorem 11.4 and the bound `R* <= delta^2 sum b_i^2`: H, P (30,985 parts, largest size 6; display (11.6) for
  four values of `theta`).
- The complete group with `T^41 x = 11` and 18 odd steps: P. 638 members; 322, 107, 30 and 3 parts of sizes 1 to
  4; 233 members congruent to 2 modulo 3, of which 200 can still carry weight; the part `(7, 1385)` and its
  capacity 386; the group of 59072 has capacity zero at 21 later times.

The four rows of the table in Appendix B.1 that these sections quote (`t = 0, 14, 70, 72`) are reproduced too.

### Remarks on presentation (not objections)

4. Section 5: the positions of the ones in a parity word count from 0. Display (5.1) needs this and the text does
   not say it; `0 <= i_1 < ... < i_j < s` would settle it.
5. Theorem 11.1 calls two constants `a` and `b`, the letters of the two starting integers everywhere else.
   Section 11.2 uses `h` for the time of the second odd step and `v` for the value there.
6. Letters with several meanings inside this block: `D` (the displacement, the lists of Section 5, `D_4`, the
   number of steps `D(U)`, a bound on the gap in Section 8.3, the tests of Proposition 10.3, `D_0`); `delta`
   (`s / sigma` in Theorem 8.2, `0.99 / 409` in display (11.4)); `p` (the odd predecessor, `log_3 2`, the period
   `p_z`); `theta` (the overlap, an exponent, a threshold).
7. Three proofs state a little more than they use; none is an error. Theorem 7.2: a stop at time `k` can be
   reached only with `k - D < h <= k`, one value fewer than stated. Proposition 8.1: `1 + iQ/3` starting integers
   give one `y`, where the text says `1 + iQ`. Theorem 6.2: the count of pairs is at most `C(Y)`, where the text
   says `C(Z)`.

### What the computation shows beyond the statements

- The overlap `theta` exceeds 0.9 once in the deadlines 0 to 90: 0.903 at `t = 86`. The condition in
  Proposition 6.1 is a real restriction.
- At the maximizing cutoff of every deadline from 0 to 90, no two favorable marked integers first meet exactly at
  the deadline (`B_boundary = 0`). I tested that term of Theorem 6.3 at 21 other cutoffs, 9 of which have such
  pairs.
- At `t = 14` display (8.1) gives 4,167 for a count of 99 among 143 pairs. The text says the estimate is
  asymptotic.

### Not done

- Lean for these sections. Good candidates, all exact statements about integers: display (5.1) with
  Proposition 5.1, display (6.1), and Theorem 11.4.
- The final bound of Theorem 7.2 as a number (it is of size `10^25`); only its proof was checked.
- The statements for `M` tending to infinity (Sections 7.5 and 8.4) are checked by hand only.

## Sections 12 to 16 (source lines 2038 to 3317), read 25 December 2026

**Objections: none.**

Every statement was redone by hand. My program `sec12_16_check.py` (log `logs/sec12-16-check.txt`, about ten
seconds) rebuilds the complete group of 638 integers from its definition, recomputes every number quoted in these
sections in exact arithmetic, and tests each general statement on random instances. I did not read the paper's
own programs. Seven numbers or rules changed on purpose each make the program fail (`sec12_16_controls.py`, log
`logs/sec12-16-controls.txt`).

### The three questions of the review guide for these sections

1. **Reusable and disjoint demands.** The rule of Theorem 15.1 is right by hand: prices add over the requests
   that may reuse mass, and only the largest price counts inside a family that needs separate portions. By
   program: display (15.1) holds in 1,144 random cases read from one allocation; and in each of the 252 random
   cases where a linear program finds no common allocation, the multipliers of that program violate display
   (15.1). Where the examples add demands, the sets are disjoint each time. In Proposition 16.1 the sets
   `{58913}` and `{58919, 59051}` differ modulo 4 (residues 1 and 3) and both lie in the group `(296, 16)` at
   time 33, of capacity 450, so 113 + 381 = 494 cannot fit. In Section 16.1 the eight classes modulo 4 of the
   two groups partition the 64 leaves. Display (15.2) keeps the intersection term for two requests that may
   overlap.
2. **The original capacities at every containing group.** Every allocation that the text uses as a witness was
   recounted against all 7,074 groups of the tree, with capacities computed from all original members, favorable
   or not: the two masses of 193 in Section 12.2; the allocation of total 7220 in Proposition 13.4; the three
   fills and the move of 79 units in Section 16.1; the six witnesses of Proposition 16.1; the witness of total
   6164 in Proposition 16.3. All stay inside every capacity. `u(E)` restricts the allowed leaves only: the
   recursion of display (13.1) along the paths, the same recursion on every node, and a linear program agree.
3. **A finite comparison without a lower bound on the covered squared weight.** I found none. No statement about
   the full population is drawn from the group of 638. Each place that could invite one says what is missing:
   Section 13.4 at its start and at its end, Section 16.3 with Problem 16.2, the end of Section 16.5, and
   Section 16.6, whose Theorem 16.5 is the statement that a saving bounded away from zero needs a fixed fraction
   of the squared weight. The illustration after Corollary 16.6 calls its inputs hypothetical.

### Section 12. When do bounds at several times agree?

- Theorem 12.1: display (12.2), the condition for equality, display (12.3), the saving of one test alone: H, P
  (400 random systems, exact; 90 cases of equality, 133 with a positive saving).
- Proposition 12.2, and the remark that the coefficients `pi_b` on `J` give the average: H, P (two linear
  programs agree on the 400 systems).
- Section 12.1: `0.99^2 x 0.0005201 = 0.00050975001` exactly, and `0.99 (g - 0.34 n) / 0.66 = 1.5 g - 0.51 n`:
  H, P.
- Section 12.2: the capacities 193, 579 and 409, 193; the average 197607; 74498 is the optimum of the system and
  is attained by 193 units on each integer: H, P.

### Section 13. One allocation on a tree of mergers

- Theorem 13.1, displays (13.1) and (13.2), the integer case: H, P (300 random trees against a linear program,
  206 with an allocation and 94 without; 300 small integer trees by listing every allocation).
- Display (13.3): H, P.
- Proposition 13.2, display (13.5): H, P (1,057 nodes of random allocations, and 907 groups of the complete
  group with `a_F = 2^i / 3^j`). That coefficient is three times the increase of the corrected position at an
  odd step: H, P.
- Lemma 13.3: H, P (deleting one failing leaf at a time ends at the same sets, 15 runs).
- Proposition 13.4: H for the argument, P for every number. 638 members, 233 favorable, 64 with positive capacity
  on their whole path; the six lines of the table; the group `(25, 15)` at time 35 with 53 members, 19 favorable
  and capacity 427; the counts (64, 155), (44, 91), (38, 44), (24, 6), (6, 0); the root interval [3437, 7220].
  I built an integer allocation of total 7220 from the intervals. It stays inside every capacity and, with its
  true masses in display (13.6), keeps all 43 leaves and the same 99 ordered mates.

### Section 14. Which starting residues can supply a visit?

- Lemma 14.1: H, P (1,284 prefixes on random trees, 225 on the complete group).
- Theorem 14.2: H, P. The order of first appearance attains every `u_i^k` at once (272 cases). Display (14.2)
  and the least mass at `j = h - 1`, with its integer rounding, are exact (204 cases). Display (14.3) holds at
  172,200 triples (path, `a`, `j`) of random allocations.
- Display (14.4), the summation by parts, `A_h(x) >= y - x` at a first meeting (all 203,203 pairs of the
  group), the weaker bound from the odd steps alone: H, P.
- Display (14.5): H, P (8,200 cases).
- Theorem 14.3: H, P. Display (14.6) exactly (48 cases). Display (14.7) in 90 cases, also in the stronger form
  with `l_k` in place of `L_k` that the proof gives.

### Section 15. Simultaneous demands on the same starting integers

- `Phi(w)` as the largest value of `sum w_x p_x`: H, P.
- Theorem 15.1: H. P: necessity in 1,144 cases; sufficiency without path bounds in 280 cases (252 without a
  common allocation, 28 with one); sufficiency with one path bound in 286 cases, where the least path sum found
  numerically equals `Phi` at the prices `q_i / y_i^2`.
- Display (15.2): H, P.
- Proposition 15.2: H, P (392 small integer instances by listing every allocation, and the eight classes of
  Section 16.1).
- The paragraph on a common corrected level: H. On the group, all members of each of the two groups of
  Section 16.1 cross 62000 at the same step: P.
- Section 15.3 and Corollary 15.3: H; as used in Propositions 16.1 and 16.3: P.

### Section 16. Two tests on a complete Collatz group

- Section 16.1: H for the argument, P for every number. The two groups; the ten capacities of the table; 7817
  at `d = 1630` and 6439 at `d = 1631` from display (15.3) over all sets of classes; the fills 1914, 2642, 1709,
  1552; the move of 79 units; 1883.
- Proposition 16.1: H for the argument, P for every number. The six lines of the table; the sizes 64, 44, 37,
  35, 34 and 64, 43, 35, 34; the capacities 280, 1153, 1709 and 280, 450, 1199; the bounds 113 and 381 (112.170
  and 380.389 before rounding up); the table 5755, 4556, 6265, 4556; the interval [27, 27.1] and
  `14 x 2^0.95`. The six witnesses, each filled in its stated order: totals 7817, 6265, 4556, 7145, 7138, 4154,
  with largest path sums 21.1379 (budget 22); 23.1453 (24); 21.2406 and 21.8811 (22 and 24); 13.1247 (14);
  26.6089 (27); 5.3246 and 11.0284 (14 and 27).
- The paragraph on 57485: P. Minima 19.72014 and 23.14533; left side 22.00180 at 177 units and 21.99732 at 178;
  the five suppliers and their loss; the root interval [34, 7138].
- Section 16.3, display (16.1): H, P.
- Proposition 16.3: H for the argument, P for every number. The same 34 leaves at budgets 22.22 and 24.24; the
  bounds 110.071 and 369.130; the table 5755, 4556, 6265, 6164; the 28 leaves; for 57545 the five capacities and
  the five sums; `alpha_0` exactly; the capacities 5755, 5392, 4556 after its removal; the witness of total 6164
  with largest path sum `22 alpha_0` at both bit lengths.
- Lemma 16.4: H.
- Theorem 16.5: H, P (500 random families of bounds, exact): the integral, the identity with the variance term,
  both lower bounds, `J <= G_0 <= J (1 + log(1 / J))`, the converse with `a = G_0 / 4`, the two example
  sequences, sharpness.
- Corollary 16.6: H, P. `Phi(1709/6265) = 0.4711588...`, `3832391969/4623272250 = 0.8289349...`,
  `Phi(101/6265) = 0.031983 < 0.032`, and `0.39056`.
- Proposition 16.7 and display (16.8): H, P. Display (16.9): H.

### Remarks on presentation (not objections)

8. Section 13.4, the sign condition. The two sentences that ask for a time with `d_i > 0`, a time with
   `d_i < 0`, and a witness "at the positive time" can be read in two ways. The table is the one where, for each
   sign, *some* time of that sign has a witness. If a witness is asked at *every* time of each sign, no leaf
   survives at any of the five thresholds. One sentence would settle it: "require a time with `d_i > 0` at
   which some `(z, w, e)` satisfies display (13.6)". Two other choices change no number: comparing the states at
   time 5 as integers or as full labels, and using the same or different replacement pairs for the two signs.
9. Two constants occur once in the paper and have no stated origin: `0.0005201` in Section 12.1 and
   `sigma = 0.000147` in Section 16.7. Both sit in statements marked as hypotheses or illustrations, but a reader
   will look for where they come from. This `sigma` is not the `sigma = 0.9499555` of Section 7.
10. Letters with several meanings inside this block: `Phi` (the integral of Section 15.1, the function
    `r (2 - r)` of Section 16.6); `S` (the allowed leaves, the support, the sum of the `U_i^2`); `J` (the tests
    with `L_b < P_b`, the reusable requests, a set of classes, the best single threshold); `P` (the group, a
    part, `P_b`); `h` (the horizon, the ratio in Proposition 16.7); `E` (a set of leaves, the bound on the
    discarded norm); `D` (children, `D_i`, `D(S)`, a family, the 28 leaves); `k` (a threshold in Section 13.4, a
    number of bits from Section 14 on).
11. Two small assumptions are used without being said; neither is an error. Proposition 12.2: the proof says
    that the feasible set contains zero, which needs `L_b >= 0` (true as soon as the system has a solution).
    Theorem 14.3: "positive individual capacity" has to mean positive on the whole path, `u({x}) > 0`, as it is
    for the 64 leaves; otherwise `l_{k+1}` can be infinite for a leaf whose mass is forced to be zero.

### What the computation shows beyond the statements

- Section 16.1: "just two groups" holds for the whole group, not only for the 64 leaves. 364 and 254 members
  cross 62000 from the two groups, and the other 20 start at 62000 or above. The exact maximum as a function of
  `d` is 7817 up to 1630, 6439 up to 1883, 4556 up to 2089, 3592 up to 3592, and 0 after that.
- Proposition 16.1, rows 1 and 5: the two special orders named in the proof are needed. The default order
  reaches the same totals but breaks the budget (largest path sum 25.3023 against 22, and 28.0520 against 27),
  and so does plain increasing order (26.8888 and 44.7858).
- An attempt to beat rows 2 and 3, the two maxima that rest on the case split: random sets of leaves, deleting
  the worst path until the budgets hold. Best totals 6197 and 4556 over 20 feasible allocations each, none above
  6265 and 4556. This does not replace the proof.
- Section 12.2: the two integers share a group only from time 37 on, and those 5 groups have capacity at least
  3261.

### Not done

- Lean for these sections. Natural candidates: Theorem 13.1 and Lemma 14.1 (finite statements about trees),
  Theorem 12.1, and the counts 638, 233, 64 of the complete group.
- Lemma 16.4 and display (16.9) are checked by hand only.
- The sufficiency half of Theorem 15.1 was tested with requests and families, and separately with one path
  bound, not with all three kinds of demand together.
- The paper's own programs for these sections (`mergers.py`, `visits.py`, `transfer.py`, `test_transfer.py`)
  were not read.

## Sections 17 to 20 (source lines 3318 to 4522), read 25 December 2026

**Objections: none to any numbered statement. One correction to the text after Corollary 20.7.**

**The correction.** After Corollary 20.7 the text gives two formulas for the support weight `p` that a permanent
miss requires, and says the first holds for `eta_0 < M_0 < b_0 / d` and the second for `M_0 >= b_0 / d`. Solving
display (20.10) on the two sides of `P_0 = M_0` puts the change at `M_0 = b_0 / b_d(1)`, which is 0.00115976,
and not at `b_0 / d`, which is 0.00155408:

- for `eta_0 < M_0 <= b_0 / b_d(1)` the requirement is `p > d^2 M_0^2 / (2 d M_0 - b_0)`;
- for `M_0 >= b_0 / b_d(1)` it is `p > b_0 / b_d(1)`.

The two agree at the change. Between 0.00115976 and 0.00155408 the first formula as printed is still a true
requirement, but a weaker one than the second: at `M_0 = 0.001360` it gives 0.00104702 where the exact value is
0.00115976. As printed, the required `p` jumps upward at `b_0 / d`, which cannot happen, since a larger `M_0` is a
weaker assumption. The reason is the cap in `min(1, M_0 / P_0)`: the solution on the side `P_0 >= M_0` is only
valid while it is at least `M_0`. Nothing else depends on it: the four entries of the table that follows and the
example with 0.20 and 0.21 are right. By hand, and by bisection on 399 values of `M_0`.

Every statement was redone by hand. My program `sec17_20_check.py` (log `logs/sec17-20-check.txt`, a little over
a minute; it takes the maximizing cutoff from `sec5_11_check.py`) recomputes every number quoted in these
sections and tests each statement on random or complete finite cases. I did not read the paper's own programs.
Eight numbers or rules changed on purpose each make the program fail (`sec17_20_controls.py`, log
`logs/sec17-20-controls.txt`).

### The questions of the review guide for these sections

Sections 17 and 18:

1. **The same rivals deleted throughout a path.** Theorem 17.1 and Proposition 17.2 use one deletion set for all
   steps. By listing every allowed deletion set: the first assertion of Theorem 17.1 in 1,379 cases, the second in
   1,200; the path minimum of Proposition 17.2 equals the true minimum in 1,200 cases. The example with counts
   (7, 3, 1) shows the difference: one deletion always leaves one high step, while the two steps taken separately
   can each be made low.
2. **The scope of the frequency assumptions.** Theorem 17.1 assumes a lower bound on the number of high steps
   and says nothing about how often it holds. Theorem 17.3 states what such an assumption cannot give: both
   extremes of the priced sum at fixed endpoint counts stay attainable with `a - 1` steps high after every
   deletion. I built those configurations from integers and listed every deletion in 200 random cases. With the
   prices `3^(j-1)` the sum depends on the two endpoint counts only, display (17.6).
3. **The signed comparison at a changing cutoff.** In Theorem 18.1 the term `B` is the number of parents above
   the current radius: checked term by term, with display (18.3) exactly, in 68 cases (deadline, cutoff, depth).
   In Theorem 18.3 the part that depends on the changing cutoff is `E_j \ D^-`: displays (18.5) and (18.6) hold
   exactly in the same 68 cases, with the count of child entries for every leaf and every one in it. The example
   at `t = 62` shows that this part can be large (1/2 out of 12/13) even when `B = 0`.

Sections 19 and 20:

4. **The ordering of the starting integers.** Lemma 19.1 on 170 complete groups with 5,725 members and 5,932 gap
   classes, every rank up to 4: each solution of display (19.1) gives exactly one member, the integers increase
   in the stated order, the positions and display (19.2) hold.
5. **The reduction to three free indices.** By hand: a segment that reaches a positive `a_i` with `i >= 4`
   contains at least 145 earlier members, and `54 f - 19 N <= 36 i - N`. By program, without the reduction:
   displays (19.5) and (19.6) on every prefix of every class of rank 1 to 5 up to `A` = 400, 220, 90, 60, 45,
   which is 4,696,378 prefixes.
6. **The 131,124 short prefixes.** Reproduced: 11556, 39408 and 80160 prefixes, and the nine other entries of
   the table (35, 48, 48; -16, 0, 0; 34, 51, 51).
7. **The initial segment.** The bound is used on initial segments only. In Section 20 every class that is left
   out is an initial segment in the order of Lemma 19.1, with `A >= K` and a first member divisible by `4^K`:
   checked on every such class in 523 cases (deadline, cutoff, `r`, `K`, `c`) with 5,560 labels. The stopping
   argument of Theorem 20.3 removes no member from a denominator, as the text says.
8. **Arbitrary deletions.** I agree with the text that the bound fails after arbitrary exclusions; the class of
   `25 x 2^62` has 187 members with 63 in residue two, as stated. No statement of Sections 19 and 20 uses the
   bound in that way.

### Section 17. Inverse steps with a fixed set of deletions

- Display (17.1) and the set `D` taken from a cutoff `2^h m`: H, P (371 random words and sets; 60 cutoffs).
- Theorem 17.1 and the values 0.0283 and 0.9717: H, P.
- Proposition 17.2: H, P.
- Display (17.4), Theorem 17.3, displays (17.5) and (17.6): H, P (200 random cases, every vector of failures).
- Proposition 17.4: H, P (200 cases by listing).
- The three examples: P for every number. The group `(11, 3)` at time 9 with counts (7, 3, 1), (6, 2, 1),
  (6, 3, 1); the group `(20, 2)` at time 7 with (5, 2, 1) and (5, 1, 1); the group `(11, 5)` at time 17 with counts
  (53, 15, 6, 2, 2), signed terms -4, 3/2, 0, 2, the span [5504, 5931], capacities (286, 95, 31, 10), and the
  bounds 271/2 and 169/2.

### Section 18. A signed comparison at several shifts

- Theorem 18.1, displays (18.3) and (18.4): H, P. Display (18.4) could be tested in 17 cases, those at a
  maximizing cutoff whose marked integers survive `H` more steps; `L` reaches 0.172 of the bound.
- Corollary 18.2: H for the argument, P for the numbers. With `H = 500`: `S = 2.071081776`, the rounded sum for
  `L` is 0.782543057, `3 (1 - L) / (2 S) = 0.15749519`; the largest first descent time up to `2^20` is 183, at
  1027431.
- Theorem 18.3, displays (18.5) and (18.6): H, P.
- The two examples: P. `t = 62`, `X = 31`, `H = 3`: `C = 2`, `S = 13/9`, `L = 1/9`, `B = 0`, terms 11/26 and 1/2;
  `t = 14`, `X = 81`, `H = 5`: `B = 20/1863`, average 899/6256.
- Proposition 18.4, displays (18.7) and (18.8), the rule for the best multiple: H, P (400 random cases, 151 of
  equality).
- Theorem 18.5, display (18.9): H, P (400 pairs of linear programs).
- Section 18.4: H, P. `D_* = 1/5 + 7 theta / 20`, 7/40, 84251/150000 and 54251/52500.

### Section 19. Residue counts when a height cutoff divides a group

- Lemma 19.1: H, P.
- The recursion for `h_i`, display (19.3), display (19.4): H, P (1,188 full classes, 1,675 prefixes).
- Theorem 19.2, displays (19.5) and (19.6): H, P. The case of rank 2: `3 f - N <= 3` on every prefix up to
  `A = 220`, and on the 108 reduced cases of the proof.
- The two examples: P. The class of `25 x 2^32` at `n = 35` has 57 members and counts (16, 17, 18) and
  (17, 18, 19) at the two cutoffs; the class of `25 x 2^62` at `n = 65` has 187 members, 63 in residue two.

### Section 20. A signed test on short parity words

- `u = E + f`, display (20.1), the columns "words" and `B` of the table: H, P.
- Theorem 20.1: H. P for each step: display (20.3) on 5,560 labels; the three norm estimates wherever their
  hypothesis holds; and the theorem before the norm estimates are applied, which is true at any cutoff,
  `C Z >= C - [E] - c [D] - B_r(c) [R]`, in all 523 cases.
- Proposition 20.2: H, P (8,448 cases, one for each `h`).
- Theorem 20.3: H. P for each step: the stopping argument and the injection that removes `P_i` even steps on
  every label; the theorem before the norm estimates, `sum u G >= C Z / (1 - c) - sum [H_(P_i)]`, in 523 cases.
- The table of Section 20.3: P. With `2^(-s)` and `(3/2 + 2^(-21))^s` rounded up to multiples of `10^(-24)` and
  exact arithmetic after that, each of the twelve entries is the value rounded down and each bound is strict.
- Corollary 20.4: H; `0.000777^2 = 0.000000603729`: P.
- The example at `t = 9`, `X = 200`: P. `C = 449`, numerator 1177/50, weights 149 and 143, the list of the label
  `(8, 3)`, the integer 227, sum of squares 87.
- Theorem 20.6: H, P. Display (20.8) on every label (it forces a passing integer in 3,515 of them); the second
  part as algebra on 300 random cases.
- The example at `t = 72`, `X = 199`: P. `u = (3, 4, 1, 1, 1)`, `L = (118, 152, 51, 68, 68) / 50`, forced
  (1, 2, 0, 0, 0), true counts (2, 3, 1, 1, 1).
- Corollary 20.7: H, P. `eta = 0.000777237424 > eta_0`; the four required values of `p`; 0.20 suffices and 0.21
  does not. The correction above concerns the sentence before the table.

### Remarks on presentation (not objections)

12. Letters with several meanings inside this block. The ones that slow a reader most: `B` (the boundary term of
    Theorem 18.1, the capacities `B_d` of Section 17.4, the length `3^r + 2K - 1`, the bounds `B_r(c)`); `h` (a
    word length, the counts `h_j`, the counting function `h_i(B)`, and in the proof of Theorem 19.2 the sign
    `sigma_2`); `s` (the sign `sigma_1` in that proof, the exponent in Section 20); `a` (the number of odd steps,
    the `a_i` of display (19.1), `u^(2 x 3^r)` in Theorem 20.3); `H` (a deletion set, a depth, the counts
    `H_(lambda, j)`); `u` and `U`.
13. Section 20.4, the example at `t = 72`: "within seven more steps" is right for reaching 1; the marked integers
    are in `{1, 2}`, which is how arrival is defined in Section 2, within six.

### What the computation shows beyond the statements

- The correction above.
- Theorem 19.2 holds on all 4,696,378 prefixes I listed, far beyond the 107 members the proof needs. With
  `N >= 52`, equality `f / N = 19/54` occurred at `N = 54` only.
- Corollary 18.2 has little room, by design: 0.15749519 against 0.15749. Without the upward rounding the sum
  for `L` is 0.782542592.
- Theorems 20.1 and 20.3 could not be tested with force at the deadlines 7 to 75. Their hypotheses held in 270
  and 68 cases, and in every one of them `delta` or `eta` is negative, so the conclusion says nothing there. The
  forms before the norm estimates are sharp: equality occurs at `t = 7`, `X = 7`.

### Not done

- Lean for these sections. Natural candidates: Lemma 19.1, the table of Theorem 19.2 (a finite computation),
  display (17.6), display (18.3).
- Theorems 20.1 and 20.3 as whole inequalities with `delta > 0` or `eta > 0`: by hand and step by step only.
- The three rows of the table with `s = 23/16`: the arithmetic only; I built no population at that exponent.
- The passage from a permanent miss to the hypotheses in Corollaries 18.2, 20.4 and 20.7: by hand only.
- The paper's own programs for these sections were not read.

## Sections 21 to 23 (source lines 4523 to 5661), read 25 December 2026

**Objections: none.**

Every statement was redone by hand. My program `sec21_23_check.py` (log `logs/sec21-23-check.txt`, about a
quarter of a minute; it uses my three earlier programs) recomputes every number quoted in these sections and
tests each statement on populations or on random and complete finite cases. I did not read the paper's own
programs. Nine numbers or rules changed on purpose each make the program fail (`sec21_23_controls.py`, log
`logs/sec21-23-controls.txt`).

### The questions of the review guide for these sections

Sections 21 and 22:

1. **The two thresholds at equality.** The `3/8` test passes at equality, so a failure is strict and the failing
   cells hold more than `8L/3` members, which gives `floor(8l/3) + 1`. The `17/50` test fails at equality, so the
   cells hold at least `50L/17`, which gives `ceil(50l/17)`. By hand. By program: in 11,626 cases (label, test,
   `h`) the failing cells are disjoint, are counted on the original lists and reach `L*(L)`. Counting equality as
   a failure in the `3/8` test breaks that count, so cells with fraction exactly `3/8` do occur. A cell with
   fraction exactly `17/50` needs a multiple of 50 members and never occurs in my populations: that convention
   is checked by hand only.
2. **The injection that deletes a block of even steps.** `W_1 <= sum H_(pi_i)` holds on every label. The second
   injection, in Proposition 21.7, moves `2 w_i` even steps to the front: 627 images, all distinct, all multiples
   of four, none favorable.
3. **The original parity denominators.** Each cell is taken in the whole list `D_lambda(Y)`. No member that
   passes lies in a failing cell.
4. **Survival in the norm estimates.** Display (21.16) needs the marked integers to stay marked to time `2t`,
   because `H_j` uses up to `t` further steps. With the true ratios it holds in the 144 cases where that is so.
   Theorem 21.3 itself needs no survival: display (21.11) holds in 946 cases (population, test, `h`), its right
   side is positive in 463, and equality occurs at `t = 22`, `X = 31`, `h = 3` for the `3/8` test.
5. **Signed integers in Proposition 22.1.** The proof keeps the sign of `v` open until it has shown
   `T^(n_0) v > 0`. Display (22.1) never holds on the 4,292 integers with `r > 0` in the four ranges up to 101,
   33, 7323 and 2441. For the first example I listed the new lists in full for `a = 0` to 3 and three values of
   `k` each: they are the old lists translated, and every singleton and frequency decision is unchanged.
6. **Different starting integers as the deadline varies.** The text says so, and the lists confirm it: the
   members move by multiples of `2^(n_0) k`.

Theorem 23.1:

7. **Parents at time `t`, images at `t - 1` and `t`.** Display (23.1) holds on every label in 684 runs (57
   populations, six selections, two choices of the bound `B`).
8. **Sum inside each final label before squaring.** The chain of display (23.4) holds in all 684 runs, with
   `sum L^2 <= sum Lbar^2 <= R_P`.
9. **Arrivals and the floor.** `W` is zero when the image arrives; `0 <= L <= H <= g'`; display (23.5) with `psi`.
10. **The time of the partner quotas.** The partner weights are those at time `j - 1`, and each pair satisfies
    `z_j(a) <= u_j^P(a)` with the prefix sums within `d_j^+`.

Theorem 23.3:

11. **Edges.** Each vertex has at most one outgoing edge, several lists can enter one vertex and they are
    disjoint, and each depth has at most `L` vertices: 804 cases (deadline, cutoff, `r`).
12. **The tail estimate at the original maximizing height.** With `D = C (V / X)^3` the tails are at most
    `s^(2i)` and display (23.8) holds in 368 cases with `V <= X`; display (23.9) at `V = X`, closest by 0.0584.
13. **Both subtractions in display (23.7).** In the example at `t = 28` the inequality is `650 <= 656`; without
    `E_r` it would read `699 <= 656`. Leaving `E_r` out makes my program fail.
14. **Corollary 23.4.** It is a disjunction and the exceptional term is not controlled, as the text says.

Proposition 23.6:

15. **A full period against a truncated interval.** Both bounds hold in 45 cases. The failures are periodic
    modulo `2^t`. The text's caution stands: the full-period count says little about the interval up to `X_t`.

### Section 21. A second height cutoff and the singleton test

- Display (21.1), the definition of a singleton, `J >= 2`, the four initial words: H, P.
- Display (21.6): H, P (every label of 71 populations; 394 passing members with `A_1 = 1`, each in a class of
  exactly two).
- Theorem 21.1: H from Theorem 21.3 and display (21.16). P for the constants, in exact arithmetic:
  `alpha = 0.379115811 < 0.379116`, `beta = 0.168408542 > 0.168408`, `rho > 0.570539798`, `K > 0.44046420`.
- Corollary 21.2: H.
- Theorem 21.3, Lemma 21.4, Lemma 21.5 with displays (21.12) to (21.14): H, P. The groups in the proof of
  Lemma 21.5 behave as described on 833 groups; 42 times a lone member of `F` has its next member counted at
  `Y_h`.
- Lemma 21.6: H, P. `gamma = 667/6336` and `1300337/6600000`; `k_0 = 18` and 26 are the least values that work;
  7315 and 27405 quadruples with least value 0. The inequality also holds directly on all quadruples to `k = 60`.
- Proposition 21.7: H, P. The injection and `u - S <= E + R` on every label; `1 - theta > 0.41680684`.
- Display (21.17), Proposition 21.8: H, P.
- Section 21.9: P. `0.120884`; `m > 0.06085`, `s > 0.00370`, `p > 0.06799`; `2.6377`; the row 0.83507, 0.66840,
  0.56840, 0.50174, each the value rounded down.
- Proposition 21.9: H, P. `h(13) = 47`, `h(14) = 54`, `72 v / 8^14 = 3.0075 x 10^(-11)`.

### Section 22. Examples and an obstruction to a local argument

- Section 22.1: P for every number. `t = 17`, `X = 67`: `N = 15`, `Y = 101`, `C m = 17`, `C s = 13`, `C p = 27`
  for both tests; `K C = 19`, `Delta_h = 25`; the rows (102, 52, 110, 40) and (133, 110, -6, -18); 62 against 44.
- Section 22.2: P. `t = 38`, `X = 4882`, label `(62, 20)`: the three even parents, the sixteen images, `u = 9`;
  the four favorable singletons fail both tests at their first depth with 1 of 3, 2 of 6, 2 of 6, 1 of 3; 7205
  and 7292 are the two members with `A_1 = 1`.
- Proposition 22.1: H, P as in point 5 above.

### Section 23. Joint restrictions on the same starting integers

- Displays (23.1) to (23.3), Theorem 23.1 with displays (23.4) and (23.5): H, P.
- Section 23.3: H, P. The tree bound never falls below the true weight left out, and it raised the sum of `L^2`
  in 22 runs.
- Section 23.4: P for every number. `t = 17`: 5636/1089, 32/33, 6692/1089; the pair (86, 89) meets at time 11 with
  weights 16/33 and 1; 7748/1089 with all incoming quotas and 6692/1089 with eligible partners. `t = 72`:
  146/121, 10/11, 256/121; 25/121 with the elementary bound; 256/121 and 10/11 with the earlier quota of the
  group `{292, 293, 294}`; weights 5/11 and 1 meeting at time 15.
- Corollary 23.2: H; its example (0.062 and 16957/140625): P.
- Theorem 23.3 with displays (23.7) to (23.9): H, P. The example at `t = 28`, `V = 501`: 60 edges entering 59
  vertices, 760, 748, 49, 49, 104.
- Corollary 23.4: H, P. `alpha_r > 0.274`; the bound is positive at `M = 2.6972` and negative at 2.6973.
- Proposition 23.6: H, P. At `t = 17`, `X = 67`: lower bound 8, count 10, `b_17 = 79967`.

### Remarks on presentation (not objections)

14. Letters with several meanings inside this block. The paper itself flags `K` and `b`. Others a reader has to
    track: `L` (the count of failures, a bound in Proposition 21.8, `L_lambda` in display (23.2), the number of
    vertices without incoming edge); `H` (`H_(lambda, j)`, the weights `H_lambda`, the sum in Theorem 23.3); `J`
    (an odd count, the bound of Section 23.2); `A` and `B` (coefficients in display (21.10), `B_lambda` twice,
    the translation in Proposition 22.1, `A(V)`, `A_t(X)`, the correction `A_(t-1)`); `Z` (the cutoff of
    Section 2, the ratio `G / u` in Section 21.9, the integer `z + 3^b k` in Proposition 22.1).
15. Section 23.8 cites two 2026 preprints for the proportion `b_t / 2^t`. The count itself is right
    (`b_17 = 79967`). For `t` up to 26 the proportion falls slowly, from 0.75 at `t = 5` to 0.579 at `t = 26`,
    and its product with `sqrt(t)` is still rising (2.953 at `t = 26`). So the range where the proportion is of
    order `t^(-1/2)` lies well beyond the values of `t` one can list. A reader who tries small `t` will not see
    the cited rate; one sentence saying so would help.

### What the computation shows beyond the statements

- Display (21.11) is sharp: equality at `t = 22`, `X = 31`, `h = 3` for the `3/8` test.
- The convention at equality matters for `3/8` and is exercised by the data; for `17/50` it is not.
- The tree bound of Section 23.3 improves the elementary one in 22 of 342 selections, the example at `t = 72`
  among them.
- `b_t / 2^t` at `t = 5, 10, 15, 20, 23, 26`: 0.7500, 0.6572, 0.6201, 0.5979, 0.5878, 0.5791; `b_26 = 38861357`.

### Not done

- Lean for these sections. Natural candidates: Lemma 21.6 (a finite computation plus one Cauchy step),
  Lemma 21.4, display (23.7).
- Theorem 21.1 at `X >= 2^20`, and Corollaries 21.2, 23.2 and 23.4: by hand, from the finite Theorem 21.3 and
  the constants, which are exact.
- Proposition 22.1 for the second example (`X_0 = 4882`): the finite check and the proof only. The lists at
  later times were not listed there; the group is too large.
- Proposition 21.9 on populations: no class with 52 members occurs at these sizes, so only the recurrence and
  the sum were checked.
- The two cited preprints of Section 23.8: I read only the abstracts on their public record pages. They agree
  with the paper's description. I did not read the theorems cited.
- The paper's own programs for these sections were not read.

## Section 24 (source lines 5662 to 6509), read 25 December 2026

**Objections: none.**

Every statement was redone by hand. My program `sec24_check.py` (log `logs/sec24-check.txt`, about a quarter of a
minute; it uses three of my earlier programs) recomputes every number quoted in this section, including the
long finite computation behind Lemma 24.5, and tests each statement where data or a model allow it. I did not
read the paper's own programs. Ten numbers or rules changed on purpose each make the program fail
(`sec24_controls.py`, log `logs/sec24-controls.txt`).

### The questions of the review guide for this section

1. **The unchanged frequency denominator after halving.** At every level `i` the singletons through `Y_i` are
   tested in the original list `D_lambda(Y)`. The example at `t = 20`, `X = 630` shows what would go wrong
   otherwise: at `Y_1 = 473` the recomputed fraction would be 1/2 and the integer 473 would pass. By program:
   Lemma 24.1 and Lemma 24.3 on 71 populations, four values of `rho`, the levels 0 to 3 and both tests, 48,544
   cases with a label.
2. **The deficit.** Lemma 24.1: `P_0 = 0`, and for each level at least `P_i` unfavorable members lie above
   `Z_i`, each in a first failed cell and each beyond `rho` times its witness. `P_i > 0` occurs in 9 of the
   cases, so the term is not empty. Under the ratio bound of Lemma 24.5 the deficit vanishes at `rho = 1.03`,
   because two members of one cell have ratio below 1.028: by hand.
3. **The height floor.** Lemma 24.5 assumes inputs of at least `2^71` and the text says it makes no claim that
   this floor is verified. The finite computation is reproduced by my own count of continuations: with 128
   thresholds, a grid of 16,384 points and 640 steps, `(2^-9 + 2c) E_61 + c (E_71 + ... + E_637) = 0.0806903`,
   below the stated 0.080691. The higher inputs cost 0.0001602, below the stated 0.000161. The total is below
   0.081 and the product below 1.028.
4. **First-entry labels and short singletons.** Section 24.4 labels a cycle component by the first cycle vertex,
   the time of first entry and the odd count, and tests the segment up to the off-cycle parent of the entry
   vertex. A favorable singleton with fewer than two odd steps passes. By hand. As a model I used the ordinary
   cycle: every `x` from 3 to 4000 enters at 2 through 4, each of 116 labels is a complete inverse list to 4,
   within a fixed parity two integers have equal labels exactly when their images do, and each target has one
   source. These labels are not the labels at a common late deadline, as the text says.

### Section 24.1. The population and the deficit

- `u_i` as even starting integers plus favorable images through `Y_i`; `m_q`; Lemma 24.1: H, P.
- The example at `t = 20`, `X = 630`, label `(20, 10)`: P. The runs of 473, the cell `{465, 473, 513}`, first
  meetings at steps 15 and 19, `Z_1 = 487`, `P_1 = 1` for both tests, the maximizing cutoff 63.

### Section 24.2. The repeated comparison

- Lemma 24.3: H, P (all four relations in the 48,544 cases).
- Lemma 24.4: H, P. The quadratic bound is nonnegative from `m = 21` and `m = 13` on and negative just below;
  the 28,336 and 4,550 smaller cases have least slack 0; the full inequality directly in 191,835 cases for each
  test, with `g` up to 20.
- Theorem 24.2: H. P for what needs no hypothesis: the comparison of one level summed over labels (2,272 cases)
  and the sum over the halved even starting integers (1,504 cases where the marked integers survive one step).
  `D_2` at `rho = 1.04` is 5.7378829, below the stated 5.737883, which gives 0.001838.

### Section 24.3. A numerical height bound for paths with distinct inputs

- Lemma 24.5: H, P.
  - The balance adds on concatenation and `V_k - 7 = T^k x (B(x, k) - s / x)`: 300 random cases, exact.
  - A small analogue (floor 16, length 10): for each of 302 odd `x` coprime to three the positive part of the
    least `x B(x, k)` is at most `f_H`, and the rounded value dominates the true one at 47,434 steps. The counts
    of continuations agree with a direct simulation of every word up to length 8.
  - The decomposition into blocks, as an exact identity, on 120 real paths above a floor of 256.
  - The main computation, as in point 3 above. `log 2 < 0.693148` by the stated series.
  - The two prices of a reciprocal sum in one residue class (300 small cases); `T^h x < (4/3) 3^J` for every
    `x < 2^h` up to `h = 12`; `3^(1/3) < 1.443`; the ratio below 0.9772.
- Corollary 24.6: H, P. Each of the six values of `D_J` at `rho = 1.03` lies below its stated bound by less than
  `10^(-6)`; 0.000259, 0.002408 and 0.000623 are the values rounded down; the bound at `J = 6` is positive at
  `M = 4.31` and negative at 4.32.

### Section 24.4. A separate peak on a permanent component

- Theorem 24.7: H. P for the constants: `(1 - R) / (1 + R) > 0.274` at `alpha = 103/150`; the bound is positive at
  `M = 4.375` for `17/50` and at `M = 3.335` for `3/8`.

### Section 24.5. One odd starting integer and the cost of its image label

- Display (24.4): H, P on 184 complete inverse lists whose members lie within the ratio 1.03 (endpoints between
  `10^9` and `10^10`, up to 393 members), 2,208 cases (list, cutoff, test). In the same lists every group has
  `P + 1` placements with `P` multiples of four (5,006 groups), and the 117 moves of `pi_s` even steps land on the
  least member of a group with `P = 3^(s-1)`, below the original, never twice in one group.
- Display (24.5): H, P. The quadratic bound holds from `n' = 20` and `n' = 23` on and fails just below; the 2,870
  and 4,324 smaller cases have least slack 0; the step to `g > 0`.
- Lemma 24.9: H; P for the case of a small complete label, on 2,783 complete inverse lists with at most two
  members and an odd minimum; the list `{44, 45}` to 17.
- Theorem 24.8: H. P: the total costs at `J = 6` are 5.8685823 and 5.3177662, below the stated 5.868583 and
  5.317767; the six entries of the table are the computed values rounded down.

### Section 24.6. Labels with three members and exactly one even starting integer

- Display (24.6): H; P for its first case on 669 complete lists with three members, one of them even.
- Corollary 24.10: H. P: the quadratic bound holds from `n' = 29` on and fails at 28; the 8,990 smaller cases
  have least slack 0; with `f = 6.27` the case `(18, 10, 17, 0)` fails by 2/25; the total costs at `J = 6` are
  5.7447509 and 5.3085940, below the stated 5.744751 and 5.308594; the four entries of the table are the
  computed values rounded down.

### Remarks on presentation (not objections)

16. Letters with several meanings inside this section: `P` (the deficit `P_i`, the product `P(y)`, the count
    `floor(e_0 / 2) + floor(e_1 / 2)`); `H` (640, the counts `H_p`, the sums `H_i`, a constant in two proofs); `B`
    (a coefficient, the balance `B(x, k)`, the count `B_i`); `tau` (5/2, then 2.48, 2.19 and 2.34); `Z` and
    `lambda` in Lemma 24.5 against `Z_i` and the labels; `f` (a coefficient, the function `f_m`); `c`.
17. Theorem 24.7 states `M <= 4.375` for the test `17/50`. The same bound stays positive up to 4.377, while the
    value 3.335 for `3/8` is the last one to three places. The statement is true as it stands.

### What the computation shows beyond the statements

- The second case in the proof of display (24.6) never occurred. It needs a complete label with exactly three
  members, one of them even, and a favorable member that is not a singleton. In the 669 such lists of my search
  (every endpoint up to 600, length up to 16) each favorable member is a singleton. The 1,663 lists of three
  members that contain a pair `4u, 4u + 1` with `u` odd all have two even members. If this is a general fact,
  the term `gamma E'_(i+1)` in display (24.6) is not needed. I have no proof; the paper's argument is correct
  either way.
- Display (24.4) held with room to spare in all 2,208 cases; equality never occurred.
- The stated bounds are tight by design: 0.0806903 against 0.080691, and each `D_J` within `10^(-6)`.

### Not done

- Lean for this section. Natural candidates: the finite parts of Lemma 24.4 and of display (24.5), and the
  count of continuations behind Lemma 24.5, which is long but purely arithmetic.
- Theorems 24.7 and 24.8 and Corollary 24.10 concern a component that is not known to exist. Their inequalities
  cannot be tested on data. I checked the arguments by hand, each counting lemma on model lists, and every
  finite computation and constant.
- The second case of display (24.6), by hand only (see above).
- The source cited for the method of Lemma 24.5 was not consulted; the paper gives its own details, and those
  are what I checked.
- The paper's own programs for this section were not read.

## Section 25 (source lines 6510 to 7460), read 25 December 2026

**Objections: none to any numbered statement.** One observation on the size of an implied constant is set out
under "What the computation shows beyond the statements".

Every statement was redone by hand. That includes the asymptotic ones (the second part of Lemma 25.4, display
(25.11), Lemma 25.6, Theorem 25.7), which no computation can settle. My program `sec25_check.py` (log
`logs/sec25-check.txt`, about half a minute; it uses four of my earlier programs) recomputes every number quoted
in the section, implements the rule (25.7) from the text, and tests the steps of the proofs on real populations
and on models. I did not read the paper's own programs. Twenty-four numbers or rules changed on purpose each
make the program fail (`sec25_controls.py`, log `logs/sec25-controls.txt`).

The true maxima for deadlines up to 26 have cutoffs of at most 81. The displayed inequalities hold there, but
with a wide margin. So I also tested each proof step by step at fixed cutoffs of several thousand, with `C(V)`
computed directly in place of the cubic bound (2.2). Those tests are the informative ones.

### The questions of the review guide for this section

1. **Proposition 25.1 and Theorem 25.2: the two directions of the projection.**
   - Forward. One source label gives one destination label at a fixed time and odd count. At a common deadline
     the destination label is `(T^i z, j + J_i(z) - b)`, also for `i > t` (41,972 cases). With first-entry
     labels: 27,098 triples (source label, time, odd count) on the ordinary cycle and 40,074 on the three cycles
     of the map with `3x - 1`, each with one destination label.
   - Reverse. A destination off the cycle, or one reached no later than first entry, has one source label. A
     destination on the cycle reached after entry can have several: up to 7 on the ordinary cycle (12 steps
     past entry) and up to 16 on the cycles of `3x - 1` (24 steps past entry), one for each entry time and
     never more than the time plus one. The paper's example (13 and 17 at time eight) is as stated.
   - The collisions of Section 25.9 use complete lists: see that section below.
2. **Corollary 25.3.**
   - `B_i^+` counts each supplying label once.
   - The indicator payment. At a common deadline 148: the real maximum is 48749/330 = 147.72 and the integer
     cases need up to 147.6. On the component 25 and 64: the real maxima are 25 and 2154661/33700 = 63.94, and
     the integer cases need 25 and 63.89.
   - The geometric discount. Theorem 25.2 with `U = X_i` gives `8^-i (rho/L)^3`.
   - The floor and the stabilization enter only through Theorem 25.2. The inequality for `B_0^+` at a common
     deadline needs neither, as the text says.
3. **Lemma 25.4 and Theorem 25.5.**
   - The sum over lengths at one destination. `theta = 1/L_r - 1/L_(r+1)` telescopes. By program: 6,204 triples
     (group, `d`, destination) in 165 real populations, each with the sum of `theta` at most one and the count
     at most `(4/3) 2^(d+s)`.
   - The Cauchy factor over times. A group has at most `2^(g+1)` times, for every length below 300. The norm
     inequality by groups holds in the same populations.
   - The two fourth moments and the summation with `1/4 < kappa < 1/2`: by hand. The summation converges. Its
     size is the subject of the observation below.
   - The mean bound (25.11) assumes `P_n^* >= e + epsilon`. At `n = t` with survival to `2t` one has `P_t^* = 1`
     and `e = 0`.
4. **Lemma 25.6 and Theorem 25.7.** By hand.
   - The count of inputs at each scale: the recursion closes once its coefficient is below 1/2, which holds
     from `D = 11` on (0.4946 there).
   - The cubic bound `F(V) <= C(V) <= V^3 / P` for marked inputs.
   - The two applications of the parity test, at lengths `ceil(log2 X)` and `ceil(log2 U)`, leave at least
     `(82/128)^2 > 1/4` of the squares.
   - The diameter argument uses the paths to the common meeting on escape, or to first entry on a cycle. These
     are simple. With labels at a common late deadline on a cycle it would fail, as the text says after the
     theorem.
5. **Proposition 25.8.** The lists are the original lists `D_lambda(Y)`. `D(n)` counts both orientations: it is
   twice the number of pairs of a list still separated at `n` (44 real cases). A pair used at both cutoffs is
   counted in the union at `n_0` and again in the intersection at `n_1`, by
   `|E_1'| + |E_2'| = |union| + |intersection|`. The paragraph on laps bounds the number of laps from below and
   says itself that this bounds no number of pairs.
6. **Theorem 25.9.** `U` is taken from the full list through `Z` at every level. The groups are by component
   label and `lambda_j`. The quota threshold is 17/50 for both tests. `R_P` includes equal pairs, and the text
   says that the bound can be met by the diagonal alone.

### Section 25.1. Charging the correction up to its first crossing

- Display (25.1) and the two rules for one step: H, P (55,200 cases, exact).
- The figure: `Q_i(12) = 1, 2, 4, 8/3, 16/9, 32/9`, with crossings of 3 at times 2 and 5: P.
- Proposition 25.1: H, P.
  - The constant. The maximum is at `a = 1.5701187`, `B = 1.258815`, and `3 sqrt(3) B / 2 = 3.2704973 < 3.271`.
    Its square is `(4/3 + s) / (1 - s)^2` with `s = 3^(-1/2)`, which I checked with exact rationals. The choice
    `r = (4W - 1) / (3n)` is the best one.
  - The series bound `B / sqrt(r)` on 2,600 pairs (time, `r`).
  - The proof step by step on 36 real populations at fixed cutoffs: 1,483 count vectors at a fixed time and odd
    count, each within `H^2 C((V + W) / q)`; the crossing part and the correction part separately; `H` taken
    as the true largest count in a window.
  - Display (25.2) as stated, its form for both orientations, and the loss in `m`: 1,296 cases at true maxima.
- `H = ceil(W)`, or `ceil(W/2)` on odd starting integers: H, P.
- The example: 0.0440273 here (stated: below 0.0441) and 0.253906 in display (8.1) (stated: above 0.2539): P.
  The order `n^(4/3) / sqrt(Q)`: H.

### Section 25.2. The number of labels supplying a large drop

- Stabilization at late deadlines (a permanent `v_0` gives `X <= v_0^3`): H.
- The weights `w_b`: H, P. The sum of `1 / w_b` over `b < 2^K` is `1 - 1/(K+1)` for `K` up to 12.
- Theorem 25.2: H. The bound `y <= rho U / q_i` rests on Lemma 24.5 and is by hand. P for the other steps:
  - On the odd integers below 6000, with five values of `L` and both choices of `c_i`: 29,714 first drops, each
    after distinct inputs and with the multiplier condition; 29,990 first multiplier crossings, each after an
    even input and at the time fixed by its odd count.
  - The label map in both directions: point 1 above.
- The example of 13 and 17: P.
- The finite version: H, P in 18 populations at fixed cutoffs. 6,924 odd survivors with a crossing lie in 4,083
  original labels and 2,868 labels at `t + n`. The destination label at `t` fixes the source label at `t + n`,
  and the difference of the two numbers of labels is at most half of the increase of the squares.
- Display (25.4): H, P (480 sets of labels at true maxima).

### Section 25.3. Forcing a pass that avoids every large drop

- Display (25.5): H.
- The integer inequality at a common deadline: H, P (339,042 cases for the two tests, least slack 0).
- The bracket: 4.9641997 < 4.9642: P. The two rows: 0.0001407 and 0.0002889, printed as 0.00014 and 0.00028.
- The integer inequality on the component: H, P (291,600 cases for the two rows and the two tests, least slack
  0). In the first row `tau (A + b) = 11` exactly.
- The two costs: 4.42794207 < 4.427943 and 4.46033496 < 4.460335: P. The three rows: 0.002209, 0.0009163 and
  0.000006604, printed as 0.0022, 0.00091 and 0.000006.

### Section 25.4. A parity test for all intervals of a given length

- `p = 0.630929754`, `sigma = 0.949955527`, `kappa = 0.488077132`; `1/4 < kappa < 1/2` for every `p` between
  0.63 and 0.631; the increments are centered; a word has reciprocal probability `2^(sigma l + kappa B_l)`: P.
- Lemma 25.4, first part: H, P.
  - The coefficient is 22.30155 < 23; the two series have the stated sums.
  - The steps of the proof on 165 real populations (14,077 discarded integers): the last step before the
    maximum is even, `A_i <= X/3`, the destination is at most `(4/3) X 2^-d`, the count at one destination and
    time, the sum over lengths, the factor `2^(g+1)`, the norm by groups.
  - The stated bound in 135 cases at true maxima. Little is discarded there.
- The rule (25.7) as a function of the word: P. In 24 complete residue systems (18,688 integers) each word
  occurs once, the correction computed from the integer is the one of the word, and the number of retained
  integers is `R`.
- Lemma 25.4, second part: H. This covers display (25.8), the fourth moment, the bound for one group and the
  sum over groups. As a check of (25.8): for walks of up to 700 steps from 0, 1, 3 and 10 the probability
  divided by `(1 + x)(1 + y)(1 + n)^(-3/2)` is at most 2.90 and 2.94 for the two signs.
- The numbers `R_(l,D)`: counted exactly for lengths up to 12 and again, by a faster version of the rule, for
  all words up to length 22; the two agree. The faster version also agrees with the exact one on 360 random
  words of lengths 40 to 800 (1,043 discards). For longer words see the observation below.
- The test on real populations depends on the rule (`sec25_rule_probe.py`, log `logs/sec25-rule-probe.txt`): it
  fails when the factor 4 of (25.7) is changed to 8 or 16. It does not notice a change of `D_g`. That is as it
  should be, because `D_g` enters only the sum over the groups, which is checked by hand and by its series.

### Section 25.5. Upper estimates on the original ordered pairs

- Theorem 25.5, displays (25.9) and (25.10): H, P (1,188 cases at true maxima, three choices of starting
  integers each). In 12 populations at fixed cutoffs every class left after the removals has at most `R`
  members. `P_n^* <= 2^n / M`, and `P_t^* = 1`.
- Display (25.11): H. `alpha = 2.590578328`: P.
- The remark with `m >= e + epsilon`: H.

### Section 25.6. An estimate independent of the meeting time

- Lemma 25.6: H. `beta = 0.024411408`, `gamma = 1.4633829`, and the two exponent identities at the split
  point: P.
- Theorem 25.7: H. `nu = 0.923839104`, `eta = 2.99437204`, `1 - 3 beta > 0`, and the identities used to
  eliminate `P`: P.

### Section 25.7. Two times for the original deficits

- Proposition 25.8: H, P.
  - 1425/1024 and 4/39; 0.001838 is 0.001838038 cut off; 0.00046154 is 0.0004615464 cut off; `Y_2 >= 393216`;
    the two logarithm bounds are 0.11766 > 0.1176 and 2.19011 > 2.19.
  - On 44 real cases (11 populations, `rho` = 1.04 and 1.01, two tests): each factor of a product has at least
    `P_i` members (14 positive deficits); 196 pairs in the unions, each with ratio above `rho`, bounded by the
    product formula, and counted in `D(n)` until its first common label.
- `V >> X^(1 - sigma/3) L(X)^(1/2)`: H. It uses `4 (23/128)^2 < 1`.
- The paragraph on laps: H.

### Section 25.8. Positive quota on the same passing starting integers

- The final quota `(F - 17U/33)_+` and display (25.14): H, P on a model. I ran the weights of Section 2 on the
  ordinary cycle with first-entry labels at cutoffs 400, 1200 and 2000. The partitions by label and `lambda_j`
  coarsen to the partition by label. On 613 source labels the favorable members of the final group are the
  images of its odd members, the final weights sum to `(F - 17U/33)_+`, each is at most one, and a selection
  of `g` of them carries at least `(g - 17U/33)_+`.
- `h <= d_1 + sqrt(h R_P / C)`: H. `(h - 0.00055)^2 / h = 0.0012375` at `h = 0.0022`: P.
- Theorem 25.9: H, P.
  - Either case of (25.15) gives at least 16/33: P.
  - Display (25.16): H. Its last case rests on the proof of Lemma 24.9.
  - The integer inequality in 553,696 cases, least slack 0: P.
  - The two costs: 4.79334289 < 4.793343 and 4.78002236 < 4.780023: P.
  - The table: 0.00066969 and 0.000021936 for `S/C`, printed as 0.00066 and 0.000021.

### Section 25.9. Two collisions on complete integer lists

Both examples are as printed: P, with integers of about 160 bits.

- Completeness. A complete class with endpoint `z = z_0 + 3^a m` at time `n` is the class of `z_0` shifted by
  `2^n m`: a member `y` has the same first `n` parities as `u = y - 2^n m`, the map sends `u` to `z_0`, and `u`
  is positive because the map sends nonpositive integers to nonpositive ones. This is my own argument. I
  checked it against inverse enumeration in 400 nonempty cases.
- First example. The four integers reach `10 + 3^45 s` at time 77 with 45 odd steps, first at most `X/50`
  there. The complete image list through `Y` is `3 * 2^76 s + {684, 685, 686, 689, 690, 691, 694, 695, 697,
  706, 707}`. The four images are its favorable members, singletons passing both tests, with least fractions
  1/2, 1/2, 2/3, 1/2.
- Second example. The four integers reach `46 + 3^35 s` at their own times 56, 53, 47, 55 with 35, 33, 29, 34
  odd steps, each first at most `X/2` there. At `t = 56` they lie in four labels of sizes 2, 1, 1, 2 through
  `X`. Their images are singletons passing both tests.
- Every input exceeds `2^71` in both examples.

### Remarks on presentation (not objections)

18. Letters with several meanings inside this section. `D`: the integer of the parity test, `D_g`, `D(n)`, the
    payment in the proof of Corollary 25.3, the lists `D_lambda`. `L`: the factor of Theorem 25.2, `L_u` in the
    rule, `L(V) = 1 + log V`, `L_q(l)`. `B`: the constant of Proposition 25.1, `B_j = log2 q_j`, the counts
    `B_i^+` and `B_i'`, `B_epsilon`. `a` and `b`: the maximum `B_i`, an odd count, two exponents, two
    coefficients. Also `g`, `s`, `r`, `h`, `e`, `P`, `U`, `V`, `H`, `eta`, `omega` and `J_i'` against `J_i(x)`.
19. In the table of Theorem 25.9 the last column follows from the printed third column:
    `(16/33)^2 * 0.00066 = 0.000155` and `(16/33)^2 * 0.000021 = 0.0000049`. From the unrounded third column
    it would be 0.000157 and 0.0000051. The printed values are valid strict lower bounds.
20. Two phrases in Section 24, seen again while re-reading it for this block, look like traces of a global
    replacement of "start" by "starting integer": "still starting integer in the four words" (proof of Theorem
    24.7) and the paragraph title "Using the one-starting integer count" (proof of Theorem 24.8).

### What the computation shows beyond the statements

- **The estimate (25.6) holds with a very large implied constant.** I found no error in its proof. But no
  computation I could do reaches the range where it describes the count `R_(l,D)`.
  - Exact count. At length 22 the rule retains 81.3 per cent of all words for `D = 2`, 89.5 per cent for
    `D = 6` and 99.4 per cent for `D = 14`. The ratio of `R` to the right side of (25.6) rises with the length
    over the whole range from 12 to 22, to 32.6, 3.97 and 0.138.
  - Sampling. I drew 200,000 words at each longer length and weighted each retained word by its reciprocal
    probability. This estimate is unbiased, and at length 22 it agrees with the exact count. For `D = 2` the
    ratio is 256 at length 50, 3,100 at 100, 131,000 at 200, 3.04 * 10^7 at 400 and 2.06 * 10^10 at 800. For
    `D = 14` it is 1.12, 14.5, 736, 2.71 * 10^5 and 4.08 * 10^8. The retained share of all words does fall:
    0.73, 0.56, 0.26, 0.021 and 4.7 * 10^-6 for `D = 2`.
  - So the implied constant is above 10^10. The estimate at length 800 is 2.06 * 10^10, with a standard error
    of about 2 per cent, and the ratio was still rising there.
  - The proof shows where this comes from. Its last series, the sum over `g` of
    `(1 + g)^(1 + 4 kappa) 2^((kappa - 1/2) g)`, converges because `kappa < 1/2`. But `kappa - 1/2 = -0.0119`.
    The value of the series is 9.7 * 10^8, and its terms grow up to `g = 357`, that is, up to times near
    `2^357`. The constants of the fourth moments multiply this.
  - Display (25.11), Lemma 25.6, Theorem 25.7 and the two estimates of Section 25.7 that use (25.6) are
    correct as stated, for large arguments and with unspecified constants. What they say at a given finite
    height depends on constants that the paper does not give and that are at least this large. The authors may
    wish to say so, as they do for the estimate in Section 8.
- In Proposition 25.8 the intersection of the two products was empty in all 44 real cases (196 pairs in the
  unions). The step for a pair used at both cutoffs is therefore checked by hand only.
- The integer constants are the least that work: 148 at a common deadline, 25 and 64 on the component, 20 in
  Theorem 25.9. Each of the three integer inequalities has least slack 0.
- In the first example of Section 25.9 the complete class at time 76 has no member above `Y`: its 11 members
  are all the positive `u <= 767` that reach 10 in 76 steps with 44 odd steps.

### A weakness of my own check, found and repaired

Two of my controls were not detected on their first run, both for Lemma 25.4. The exact and the fast version
of the rule had been compared only on words of length up to 12, where the divisor 8 in `h_u` never matters. And
one control changed an inequality that is far from tight in the data. I added the comparison on long words
and replaced that control by two others. All 24 controls are detected now.

### Not done

- Lean for this section. Natural candidates: display (25.1), the three integer inequalities, the sum of the
  weights, and the two examples of Section 25.9, which are arithmetic on integers of 160 bits.
- The asymptotic statements (second part of Lemma 25.4, (25.8), the fourth moment, (25.11), Lemma 25.6,
  Theorem 25.7) are checked by hand only. My numerical work on them shows the size of the constant and
  nothing about the exponents.
- Theorem 25.2 as a whole, Corollary 25.3 and Theorem 25.9 concern populations that are not known to exist. I
  checked the arguments by hand, the steps on real trajectories and on models, and every finite computation.
- The paper's own programs for this section were not read.

## Section 26 (source lines 7461 to 8394), read 26 December 2026

**Objections: none to any numbered statement.** Two points for the authors are set out below: which form of the
multiplier restriction the section uses (remark 21), and how large `q` must be in Theorem 26.7 (under "What the
computation shows beyond the statements").

Every statement was redone by hand, including Theorem 26.7, which is asymptotic. My program `sec26_check.py`
(log `logs/sec26-check.txt`, five to seven minutes, no other file needed) builds the four finite estimates `U_H`,
`V_H`, `B_H` and `F_H` from the text alone and recomputes every number quoted in the section. I did not read
the paper's own programs (`contacts.py`, `test_contacts.py`, `outlets.py`). Thirty-seven numbers or rules changed
on purpose each make the program fail (`sec26_controls.py`, log `logs/sec26-controls.txt`).

The numbers reproduced:

- the table of Section 26.4 (all fifteen entries), the text on `X = 14` and the example `X = 157` with its figure;
- the two rows of Corollary 26.5 and display (26.4);
- the example after Proposition 26.6 (the counts 33, 32, 21 and 43, and the label of 327);
- Theorem 26.7: `D_0 < 18`, the 1,676 bases, the bounds 0.459178, 0.021218 and 0.481, and the inequality between
  the two powers;
- Section 26.8: both 72-bit searches (2,210,296 and 556,773 nodes, 0.01709; 621,034 nodes) and the four
  stopping times;
- the tables of Proposition 26.8 and of the conditional comparison, and the finite check at the end.

Sections 26.1 to 26.4 are finite statements about any actual population, so they can be tested on the ordinary
cycle with first-entry labels. I did that for every cutoff from 5 to 26 (see Section 26.2 below), and the same
for the monotonicity in Proposition 26.6. Sections 26.5, 26.7 and 26.9 concern populations that are not known
to exist, or are asymptotic: there the arguments are checked by hand and the arithmetic by program.

### The questions of the review guide for this section

1. **Lemma 26.1 and Theorems 26.2 and 26.3.**
   - Restricting a later common path to an earlier terminal vertex. The part of a chosen path (or cycle) inside
     an earlier piece is empty or a path ending at that piece's terminal vertex. In the empty case every vertex
     of the earlier piece continues from its terminal vertex along one common path, which adds the same two
     counts to all. By program: 1,684 restrictions of a later choice to an earlier piece, on 20 real graphs,
     each equal to an allowed choice there.
   - The two outside budgets. In `U_H`, `v_i` counts all other members of the true source through `X`, with
     `sum s_i v_i = C - C_0`. In `V_H`, `v_i` counts only the odd members outside the piece of `X`, with
     `sum (s_i + v_i)^2 <= C`. Extra even members only raise the source square.
   - Both orientations. `C - C_0` counts ordered pairs in different pieces, so it is even, and
     `2 s_i v_i <= C - C_0`. Under restriction a fragment of size `s` splits into sizes `s_j` and the pair count
     rises by `s^2 - sum s_j^2`, which is even and at least `2 s_j (s - s_j)`.
   - Only unfavorable members can vanish. A favorable member of an image list has its odd parent through `X`,
     and the edge from the parent is recorded at every horizon. The program asserts for every list it builds
     that the favorable members are exactly the images of the fragment's odd members.
   - Contracted groups cannot split. A group formed by `H` lies in one piece and one list. In the recursion a
     contracted leaf goes wholly to one side of a split. The recursion equals the maximum over all admissible
     binary trees in 300 random classes (57,192 trees).
2. **Theorem 26.4 through Proposition 26.6.**
   - Both signs of the odd-count difference. For `b < 0`, and for `b = 0` with `d >= D`, the comparison integer
     has an odd step before entry, so it is off the cycle. Doubling it lowers `d` by one, and one displacement
     per `b` is enough. For `b > 0` the comparison integer can be a cycle vertex, so the proof sums over
     `d >= d_b`, which gives the factor 8/7. On the ordinary cycle doubling fails for the vertex 1 only.
   - A mark anywhere in a class. The score is one only if no fragment of the class is marked, fragments with
     no odd member included. Exposure belongs to the whole label.
   - All witnesses appear. A witness lies below `rho X / min(2^D, 2^(1/3) A) < X`, because `rho^3 < 2`, so it is
     a vertex through `Z` and joins the piece of `X` in the end.
3. **Theorem 26.7 and Section 26.8.**
   - The two arrival lists (at most `f + K` odd steps; age at most `f + H`) are lists stopped at `z_f`. The
     paper says itself that neither certifies membership in a permanent component.
   - The six-digit average. The recursion for `D_h` equals the average of the direct sum over strings, taken
     over the next ternary digits (14 exact comparisons). The total is 0.480394 < 0.481.
   - The split at `m = floor((q - f - sqrt q) / alpha)`. Up to `m` blocks the residues of `n` modulo `3^k` are
     equidistributed in the progression, with relative error `O(2^(-sqrt q))`. Beyond `m` the proof uses only
     the count `2^r` of inverse paths.
   - The geometric tail. `sum_r (2 eta_s)^r` converges because `2 eta_s < 1`. The decay needs
     `(3/2)^(27*523/20) < (3 (1 - 2^(-27/20)))^477`, which holds: the logarithms are 286.27864 and 286.463033.
   - The last input below half the cutoff: the start just after it lies in `[n/2, 3n/4 + 1]`, where the scale
     argument and (26.6) leave nothing.
   - The two 72-bit integers. The first is checked for all arrivals to `z_38` through age 75. The second is
     checked for isolation of its piece at horizon 72. Both searches are reproduced node for node.
4. **Proposition 26.8 and Lemma 26.9.**
   - Proposition 26.8 excludes an image label with a multiple of `2^r` at any height and pays
     `(1.542001 / 2^r)^3`. `F_H(D, A, r)` and the conditional comparison exclude through `Z` only, with
     `V = Z <= 1.503001 X` at the first level.
   - Fixed parity across entry. Division by `2^r` keeps labels distinct even when the halvings pass entry: a
     label reached by halving through entry is a single integer. The lists `{8}` and `{32}` of the finite check
     are of this kind (entry times 2 and 4, against 3 and 5 halvings).
   - The singleton exception. An all-even testing segment gives a label with one member, so for `d > 1` the
     first odd step lies in the segment and the move of two halvings stays in the label.
   - The last table is conditional on the two inputs `q_*`, as the text says.

### Section 26.1. A common path for all entry times

- Each piece has one terminal vertex or one directed cycle: H, P (143 pieces).
- An actual population is a union of whole pieces: H.
- Lemma 26.1: H, P (see question 1). No cycle contains a multiple of three, since the only predecessor of a
  multiple of three is its double: H, P (below 30,000).
- The image list of a fragment and its favorable members: H, P (assertion in every run).
- The weights through time `H` are exact for the true choice, because two integers with equal state by time
  `H` lie in one piece: H. P: in every list the weights of each group at time `H` add up to its quota, and no
  merger has more than two children.
- The exclusions. Each is a necessary condition for the actual selection: H.
  - The multiplier test through `H` on a prefix with distinct inputs (see remark 21 for its form).
  - The known runs up to an off-cycle terminal vertex. On first entry an all-even known word is allowed,
    because the true segment may be all even.
  - For a chosen path or cycle, the exact segment through the last vertex off it.

### Section 26.2. Two ways to charge missing members

- The two formulas for the number of additions, `(1 + floor(17u/33) - f)_+` and `(ceil(3u/5) - f)_+`: H.
- The recursion over cells for `P_i`: H, P. It equals a search over all sets of additions on 2,378 random
  lists; the additions change the value in 380 of them.
- Theorem 26.2: H, P.
  - The upper bound `C`: `P_i <= s_i` and the budget identity.
  - Monotonicity of `U_H`: replace `v` by `v_j = v + s - s_j`; the extra known odd parents are allowed
    additions; the earlier weights are not smaller. Then Cauchy.
  - Monotonicity of `V_H`: use `a + v`; the earlier `P_i(a + v)` is at least the later `P_i(v) - a`; the quota
    ceiling does not fall; the size charged falls by the even members.
  - Eventual equality: the piece of `X` exhausts `C`, so no budget is left.
- By program, on the ordinary cycle with first-entry labels and the true `C = C(X)`: for every cutoff from 5 to
  26, `L = 8` and 16, both tests and 15 horizons from 1 to 130 (1,320 cases),
  `R_P <= B_H <= min(U_H, V_H) <= C`; each of the three is nonincreasing in `H` (416 strict decreases) and all
  equal `R_P` at the last horizon. Here `R_P` comes from a separate routine that works with the true labels
  and no graph. `U_H < V_H` in 68 cases, `V_H < U_H` in 80, `B_H` below both in 12, `B_H > R_P` in 296.
- The remark after the proof: `T(x) + 1 <= (3/2)(x + 1)`, and the piece of `X` found by inverse search with the
  pruning rule equals the piece found by scanning: H, P (8 cases, 1,200 vertices, 23,526 branches pruned).

### Section 26.3. One partition and all known mergers

- At most two children per merger: H, P.
- The multiplier `(a + b)_+ / (a_+ + b_+)`, zero at a zero denominator, is nondecreasing in each variable: H
  (three cases for the sign of `b`).
- Theorem 26.3: H, P (the chain above).
  - `B_H <= U_H`: with `v_i` the size of the rest of the class, the constraints of (26.1) hold.
  - `B_H <= V_H`: with `v_i` the odd members of the class outside the piece of `X`; the score is at most the
    quota of the root.
- The exact recursion at the root split: H, P (300 random classes; the order of mergers changes the final
  weight in 152 of them). There are 105 binary trees on five labeled leaves and 945 on six.

### Section 26.4. Two fixed-cutoff comparisons

- `C(14) = 16` and `C(17) = 21`: P. By hand: through 14 the only label with two members is `{12, 13}`; through
  17 also `{14, 15}`.
- The table: P, all fifteen entries. The first row (12, 15, 6) also by hand before the program existed:
  - `U_1 = 12` is reached by choosing the piece of 14 alone, with four fragments and budget 12;
  - with both pieces chosen the value is 6;
  - `V_1 = 15` because the fragment `{14}` has no odd member.
- The text on `X = 14`: P, H. Images 2, 5, 8, 11, 17 keep weight one; 14 and 15 first meet at time 6 at
  `(20, 4)`; the weight of 14 becomes 16/33; `1 - 5701/6534 = 833/6534`.
- The example `X = 157`, `Y = Z = 236`, `L = 16`, `H = 2`: P, H.
  - The source label `(2, 24, 11)` through 157 is 153, 156, 157; the image label `(2, 23, 10)` through 236 is
    228, 229, 230, 236, all in the piece of 157.
  - Both tests select 230 only, with weight one at `H = 2`; 236 begins with two even steps.
  - Mergers at `(86, 1)` at time 3, `(65, 2)` at time 5 and `(11, 6)` at time 14, and not earlier.
  - The known tree gives 230 the final weight 0; the final quota is 32/33. The actual final weight is 0 too.
- The table does not change under the other readings I tried (see remark 21), nor under the weak test.

### Section 26.5. Comparing labels at different times

- The differences `(d, b)` do not depend on the common vertex; a comparison at fixed `(d, b)` is a partial
  injection of labels; exposure does not depend on the member: H.
- Theorem 26.4: H.
  - `y` lies between `x 3^b 2^(-d) / rho` and `rho x 3^b 2^(-d)` by Lemma 24.5 on the two paths.
  - `27^b 8^(-d_b) <= 1 / (A^3 w_|b|)`, so both sums converge.
  - By program: `d_b` by integer comparison for `0 < |b| <= 2047`; every term lies between
    `1 / (8 A^3 w_|b|)` and `1 / (A^3 w_|b|)`; the weights from 2048 on add up to 1/12.
- Corollary 26.5: H, P.
  - `D = 4`, `A = 16`: `5.73457e-4 <= E <= 6.20819e-4 < 0.000621`, and `0.00066 - 0.000621 = 0.000039`.
  - `D = 6`, `A = 64`: `8.96026e-6 <= E <= 9.70029e-6 < 0.00000971`, and `0.000021 - 0.00000971 = 0.00001129`.
  - The last sentence. A label with an odd member has a positive odd count before entry or is one odd cycle
    vertex, so `D` halvings of a member cannot cross entry: H, P (58,982 cases).
- Display (26.4): `16 (1 + a/8 + (a/8)^2) / (1 + a + a^2) = 877/127` at `a = 6/7`: P, exact.

### Section 26.6. A finite test on the remaining labels

- Proposition 26.6: H, P. On the ordinary cycle `F_H` is nonincreasing in `H` and ends at a direct count from
  the true labels, in 264 runs (cutoffs 5 to 26, three pairs `(D, A)`).
- The example `X = 500`, `C = 2684`, `Y = 750`, `Z = 751`, `H = 300`, strict test: P.
  - One piece, with the cycle visible; its fragments are the true labels.
  - `L = 8`: 33 supplying labels. At `(4, 16)` only the label of 327 goes, with triple `(2, 90, 52)`, image
    list 487, 491 and witness 2: 32 remain. At `(3, 7)`: 21.
  - `L = 16`: 45 supplying labels, and 43 at `(4, 24)`.
  - The four estimates agree there: `U_H = V_H = B_H = R_P` (25.8815 for `L = 8`, 47.5750 for `L = 16`).

### Section 26.7. A singleton maximum through a long observation window

- Display (26.5) and the counts (26.6): H, P (11,133 inverse nodes from four starting points; `b` is 1; 2; 3
  or 4 for zero, one, two even steps).
- Short strings: H, P.
  - `D_0 = 17.971747 < 18`.
  - The recursion for `D_h`: 14 exact comparisons with the average over the next ternary digits.
  - 1,676 bases through 20 even steps. Their part is 0.4591772 < 0.459178, the rest is
    0.0212171 < 0.021218, and the total is 0.480394 < 0.481.
  - The transfer to the progression and Markov's inequality: H.
- Long strings: H. The inequality between the two powers and `2^(-27/20) < 392293/10^6`: P, exact integers.
- The two low starting integers: H. `0.49^(-2/3) = 1.60893 > 1.504`.
- All heights: H, P. The ratio of the term `r = 0` is at most `3 / (3/2)^6 = 0.2634 < 0.264`, and
  `0.264 + 1/8 + 1/16 + 1/4 = 0.7015 < 0.702`.
- Observed paths, and the last paragraph on the rule (25.7): H.

### Section 26.8. Two checks at 72 bits

- `n = 2^71 + 14 * 2^38 - 1`: P.
  - `n = 96` modulo 729, `f = 38`, `z_f = 11603727917213776536865331933`.
  - 2,210,296 inverse nodes to depth 75 with at most 26 even inversions, 556,773 of them with more than 38
    odd inversions; only `n` and `z_1` lie through `Z`.
  - The weighted sum is 0.0170897 < 0.01709.
  - Directly, without the bounds: 209,320 of these arrivals lie below `2^20 n`, which is all of them at that
    height. At each one except `n` the ratio `C_R n^3 / R^3` is below one; it is largest at `z_1` (0.5926).
    The largest label has 11,523 members.
  - The path falls below `n` at step 124 and reaches one at step 477.
- `n = 2^72 - 1`: P.
  - The path `z_0, ..., z_73`, with `z_72 = 3^72 - 1`; only `n` and `z_1` lie through `Z`.
  - 621,034 other inverse nodes within depth 72 after pruning, none through `Z`. The deepest lies at depth
    61, so the depth limit never acts: the pruning rule alone ends the search.
  - `2^71 - 1` reaches `z_74 = (3^72 - 1)/4` in 73 steps (71 odd, one even, one odd), and `(n/v)^3 > 8`.
  - The path falls below `n` at step 268 and reaches one at step 600.
- Both integers keep `2^i < 3^(J_i)` for `1 <= i <= 72`, so the rule (25.7) keeps them at every length: P.

### Section 26.9. Initial halvings on both labels

- Proposition 26.8: H, P.
  - `rho Y <= 1.542001 X` for `X >= 2^71`.
  - `D = 4`, `A = 24`, `r = 5`: `E <= 3.36704e-4`, and the difference is `2.11403e-4 >= 0.0002114`.
  - `D = 6`, `A = 96`, `r = 6`: `E <= 5.26100e-6`, and the difference is `1.75234e-6 >= 0.00000175`.
- Lemma 26.9: H, P.
  - `8n + s_d - d^2 <= 8` whenever `d = 1` or `n < d`, with equality at `d = 3`, `n = 2`; over all cases the
    largest value is 16.
  - The move `v' = v + 2^(e-2)` keeps the first-entry label whenever the first odd step is before entry (49,983
    cases); the second move `v'' = v' + 2^(e-4)` too (12,485 cases). The residues modulo three differ.
  - `1.500016 (1 + 5 / (16 * 2^71)) < 1.503`.
- The conditional comparison: H, P.
  - `L = 8`, `q_* = 0.0401798`, `(D, A, r) = (3, 24, 3)`: `1.21453e-4 >= 0.00012145`.
  - `L = 16`, `q_* = 0.0023598`, `(D, A, r) = (4, 48, 5)`: `6.61096e-6 >= 0.00000661`.
- The finite check: P. The counts go from 33 to 32 and from 45 to 44. The extra exclusions are the lists `{8}`
  and `{32}`.

### Remarks on presentation (not objections)

21. **Which form of the multiplier restriction.** Corollary 25.3 displays the restriction as
    `T^i x > x / (L (w c_i)^(1/3))` and adds that its bounds also hold when one requires
    `q_i < L (w c_i)^(1/3)` whenever the preceding inputs are distinct. Theorem 25.9 selects by "the multiplier
    restriction in Corollary 25.3". Section 26.1 rejects a candidate "if the multiplier test fails through `H`
    on a prefix with distinct inputs".
    - The numbers of the examples are those of the second, stronger form, with `c_i = i + 1` and with the test
      continued on the cycle while the inputs stay distinct. With it my program gives the paper's 33 and 45
      supplying labels at `X = 500`.
    - With the displayed form the counts are 36 and 45, and `R_P` at `L = 8` is 29.8053 in place of 25.8815.
      The two forms differ on 8 parents there. The least is 119: `q_23 = 2^23 / 3^10` reaches the threshold at
      the step from 2 to 1, while `T^i x` stays above `x / (L (w c_i)^(1/3))` at every `i`.
    - Theorems 26.2 and 26.3 hold with either form, provided `R_P` and the finite rule use the same one. If
      `R_P` is read with the displayed form and the rule of Section 26.1 with the stronger one, the lower
      inequality fails on this example (29.8053 against `U_300 = 25.8815`).
    - A sentence saying that Section 26 uses the stronger form would settle it. The table of Section 26.4 is
      the same under both.
22. A trace of a global word replacement, like those of remark 20: in the proof of Theorem 26.7, "If any input
    is below `n/2`, starting integer just after the last such input" (source line 8124) should read "start
    just after".

### What the computation shows beyond the statements

- **How large `q` must be in Theorem 26.7.** By my reading of the proof, its long-string step bounds the
  expectation of the long sum by a constant times `g_s^K / (3 (1 - eta_s))^m`. With `K` and `m` as defined,
  the logarithm of this factor is `-0.0001163 q + 0.3789 sqrt(q) + O(1)`. It is 3.528 at `q = 72` and 263.91
  at `q = 10^6`, and it is negative only from about `q = 10,626,000` on. So the theorem, as proved, speaks
  about integers of more than ten million bits. That is not an error: the statement says "sufficiently
  large". The 72-bit integers of Section 26.8 are covered by their own finite searches, not by the theorem.
- **The conclusion itself at small sizes.** For `q = 36` and `q = 40` I listed every integer of the
  progression (89 and 360 of them) and all arrivals to `z_f` with at most `f + K` odd steps through height
  `8n`. In every case only `n` and `z_1` lie through `Z`, and `C_R / R^3` has its only maximum at `n` through
  that height. So the conclusion is common at sizes far below those the proof reaches.
- **Why 96.** Among the 729 residues, 96 gives the least value of the bound over the 1,676 bases. With the
  exact constants in place of the rounded ones the part of these bases is 0.458891.
- **The counts in (26.6).** For three to six even steps the true counts are 2, 3, 4, 6, far below `2^r`.
- **Isolated paths.** For `n = 2^k - 1` at horizon `k`, the piece of `n` is its own path for
  `k = 6, 8, 10, 12, 14` and for no odd `k` in that range. There all four estimates equal one at `C = 1`, for
  both branches, both tests and both `L`.
- **Equal odd counts.** At `X = 500`, `L = 8`, with `A = 10^6` only comparisons with equal odd counts can
  expose. The counts for `D = 1, 2, 3, 4` are 24, 33, 33, 33 of 33. So nine supplying labels have a comparison
  with equal odd counts and a time shorter by one, and none has one shorter by two or more; in particular none
  contains a multiple of four through `Z`.

### A weakness of my own check, found and repaired

- The first run of the controls missed three of its 35 planted errors.
  - The threshold `d >= D` changed to `d > D` in (26.3): no number of the paper's example depends on it. I
    added the test with `A = 10^6` above, which does.
  - Two changes to the second 72-bit search (the pruning rule, the depth): the program printed the count
    621,034 but did not assert it. The assertion is there now, and I then went through the program so that
    every value it prints is asserted.
- With the count asserted, a depth of 71 in place of 72 was still not detected. The reason lies in the search
  itself: its deepest node is at depth 61. The control now cuts at depth 60, and the program asserts the
  depth 61.
- In the final run all 37 controls are detected (two were added along the way).
- On real populations the additions never changed a value of `P_i` (20,808 comparisons with the direct search,
  none with an effect). The comparison on random lists is the one that tests the additions.
- A test on labels all of whose members are favorable found no label with a multiple of four, so it tested
  nothing. I removed it. The two moves of Lemma 26.9 are tested directly.
- The rule that a proposed path avoids multiples of three never changed a value: the program gives the same
  results without it. So the program does not test that rule. The fact behind it is checked on its own.

### Not done

- The escape branch on real data: no escaping component is known. The estimates were run for that branch on
  isolated paths only.
- The global maximum of `U_H`, `V_H`, `B_H` at `X = 157`: there are too many pieces for my search. I checked
  the fragment of the example.
- Theorem 26.4, Corollary 26.5, Proposition 26.8, Lemma 26.9 and the conditional comparison on a population
  with the height floor: none is known. The arguments are checked by hand and the arithmetic by program.
- Theorem 26.7 for some explicit large `q`: the proof gives none below about ten million bits.
- Nothing from this section is in Lean.

## Sections 27 and 28, Appendices A and B (source lines 8395 to 9035), read 26 December 2026

**Objections: none to any numbered statement.**

Every statement was redone by hand, including the asymptotic ones (Corollary 27.3, Theorems A.1 and A.2). My
program `sec27_app_check.py` (log `logs/sec27-app-check.txt`, about 15 seconds; it needs numpy and mpmath and
no other file) recomputes every number quoted in this block. Its main item: for each of the twelve rows of
Theorem A.2 it builds, from the recipe in the text, a function `U` of the kind the theorem asserts to exist,
and then verifies both rows of display (A.2) in rational arithmetic for every integer `r`. I did not read the
paper's own programs (`check_windows.py` and the others named in Appendix B). Twenty-eight numbers or rules
changed on purpose each make the program fail (`sec27_app_controls.py`, log `logs/sec27-app-controls.txt`).

Theorem 27.1 is a finite statement about any two trajectories, so it can be tested on real ones. Corollaries
27.2 and 27.3 and Appendix A need a population with the cubic bound (27.2) and a pair that synchronizes inside
it. None is known, so there I checked the arguments by hand, the counting steps on real pairs, and all the
arithmetic by program.

### The questions of the review guide for this block

1. **Theorem 27.1.**
   - One lag per block, before the pair is chosen. The lag depends only on the block and on the factor 1.9: it
     is the `k` with the least `b_k(1.9)`. In each of the 20,000 blocks of 53 consecutive lags that begin at 1
     to 20,000 this least value is below 0.965 (the largest is 0.962926; the proof gives
     `0.95 * 2^0.022 = 0.9645978`). A block of 52 would not do: the 52 lags from 112 on all have
     `b_k >= 0.965`.
   - Incoming times at each target. For a fixed lag a target time `t` has at most one source time, the one
     exactly `k` odd inputs earlier. Times are counted, not values, so this holds on repeated laps of a cycle.
   - An integer at several times. The paper's example `x = 1` is of this kind and is reproduced below.
   - The three outcomes. They are disjoint by definition. Outside all three the multiplier `3^k / 2^(t-i)` is
     at most `b_k`, because both ratios `x_t / x_i` and `y_t / y_i` are at least the multiplier. The program
     asserts this at every such time, on 1,590 pairs of real trajectories.
2. **Corollary 27.2.**
   - The cubic bound and the stopping rule. `#(V ∩ [1, V]) <= C(V) <= C (V/X)^3` by the diagonal pairs, so
     every member is at least `B`. `H` is the first time either correction reaches the gap; `b = 0` is always
     allowed; then `S > 9 Delta / 4` and `Q_i x_i <= 2X` before `H`. All of this holds on 5,305 synchronizing
     pairs below 2000.
   - Only intervals containing a disagreement. A time lies in at most `k + 1` candidate intervals, since each
     holds exactly `k + 1` odd inputs. The bound is reached in 502 of the pairs.
   - Both estimates for the ordered values, with multiplicity. Among `s` occurrences the `j`-th smallest is at
     least `B max(1, (j/nu)^(1/3))`, and the weights add up to at most
     `2 C^(1/3) min(s, (3/2) nu^(1/3) s^(2/3))`: by hand, and on 400 random sets obeying (27.2).
   - The example. With 234 disjoint intervals `s = 4769`, and the second inequality of (27.3) fails
     (`s^2 = 22743361` against 22841289.4). With 235 both hold. The first inequality alone needs only
     `s >= 426`.
3. **Corollary 27.3.**
   - A time kept for the largest lag has a target and equal parities for every shorter lag, because the shorter
     interval lies inside the longer one (28,239 cases).
   - All ratios share the initial time `i`. The paper says itself that this gives no chain of successive gains.
   - `1 - 0.95 * 2^0.022 = 0.0354022 > 0.035` and `(0.035 - 0.01) / 0.99 = 0.02525 > 0.025`.
4. **Appendix A.**
   - The two limits. `B -> infinity` is used three times: the omitted share `sum (n + 1) / n^4` tends to zero,
     the relative correction in a good window tends to one, and the average of `b_k` over about `n_t / alpha`
     lags converges. `log X = o(G_*)` is used once: the windows that run past `H` weigh
     `O(C^(1/3) log X) = o(S)`.
   - Incomplete intervals. A window that runs past `H` gets `t = i`, and all such windows are omitted.
   - Earlier odd inputs for each target. Each odd count `k` gives at most one source index; `k` ranges up to
     `n_t / alpha + O(log n_t)`, and the window of a source holds at least `n_i / alpha - O(log n_i)` odd
     inputs.
   - Theorem A.2 needs `nu B^(2z/(3-z)) = o(G_*)`. It enters only in display (A.3).
   - The twelve estimates. All twelve are confirmed by my own construction (see Appendix A below).
5. **Section 28.** The restriction on a proposed pair and the population argument that would have to produce
   such a pair are stated apart ("A population argument would still have to produce such a pair from every
   remaining hypothetical exception"). Section 28.2 and the last sentence of Appendix B say that the bound at
   arbitrarily late times remains open.

### Section 27.1. Which steps carry the correction?

- `S = 3 (A_H(x) - A_b(x))`: H, P (exact, on every pair used below).
- Display (27.1) and `x_t / x_i >= Z_(i,t)`, also for `y` under equal parities: H, P.
- The figure: 27, 41, 62, 31, 47, 71, 107, 161; the third odd value after 27 is 47, four steps on: P.

### Section 27.2. A comparison that allows repeated values

- Theorem 27.1: H, P.
  - `2^84 < 3^53` and `3^530000 < 2^840031`, so `0 < delta < 0.0031`; in fact `delta = 0.0030125382`.
  - The formula `b_k(beta) = beta 2^(-{log2 beta - k alpha})` against the definition, for `k` below 400.
  - The grid argument: the shifts are below `1/53`, so no two points cross and every gap is below
    `1/53 + 0.0031 < 0.022`.
  - `0.95 * 2^0.022 < 0.965`, as the integer inequality `2^22 * 950^1000 < 965^1000`.
  - The block from 1: `k = 17` and `b_k = 3^17 / 2^27 = 129140163/134217728 = 0.962169`.
- The example `x = 1`, `y = 1 + 2^180`, `H = 180`: P. Equal parities through 180 inputs and not at the next
  one; 90 odd inputs with weights in ratio 4/3; the last 17 carry 0.99248 > 0.992, all of it the first event.

### Section 27.3. A bound for one synchronized pair

- Display (27.2) from the diagonal pairs at a cubic maximum: H.
- Corollary 27.2: H, P (see question 2). The greedy choice by earliest right endpoint gives disjoint intervals
  and a point in every interval of the third event: 3,762 such intervals on the test pairs, up to 12 disjoint.
- `sum_(j <= s) j^(-1/3) <= (3/2) s^(2/3)`: H, P (`s` below 4000).
- The example `(10^10, 10^18, 1, 30, 1)`: P. `k = 17`, `D_* = 3.783081e+08`, and the least admissible number of
  disjoint intervals is 235.

### Section 27.4. Repeated growth from the same time

- Corollary 27.3: H; its arithmetic P.
- The blocks beginning at `2^j`, `j >= 6`, are disjoint; the first three give the lags 111, 164, 270: P.

### Section 28. What remains to prove

- Section 28.1: the references are right. Proposition 16.1 gives the finite loss and Theorem 16.5 the
  equivalence. The number `0.0002114` with `F_H(4, 24, 5)` is the first row of Proposition 26.8.
- Section 28.2: consistent with Corollary 2.2.
- Section 28.3: H, P. For the list `a_i = a_1 + 3(i - 1)` the displacement given the smaller index `i` takes
  each of the `2(k - i) + 1` values once, so the remainder of display (3.2) is zero and
  `E log |A(a)| = log(rho_E M) + K_E` holds exactly (`k = 2, 3, 7, 40, 500`).

### Appendix A. Growth in short intervals

- Theorem A.1: H. By program:
  - `1 - (5/4) / (2 ln 2) = 0.0983156 > 0.098`;
  - the average of `b_k` over 400,000 lags equals `beta / (2 ln 2)` to four digits, for five values of `beta`;
  - `W(b_k / 2^a) = 2^min(a, D_0)`, exactly;
  - `sum q_s <= 2S + 2 q_H` over all times of the interval (200 trajectories).
- Theorem A.2: H, P.
  - The table. From display (A.1) with `D_0 = 2, 3, 4` the bounds are 0.1393, 0.0195 (and a negative value,
    the blank entry); 0.1818, 0.0707, 0.0153; 0.2093, 0.1045, 0.0422. Each printed entry is the value cut
    after three digits.
  - `delta = 53 log2(3/2) - 31` is the `delta` of Theorem 27.1. The integer part of `53 log2(Z/A)` is `r` or
    `r + 1` (3,000 random cases), and an odd step raises `r` by 31 or 32.
  - The twelve rows. For each one the iteration described in the text stabilizes (after 4,718 to 13,249
    sweeps). Rounded to ten decimals, the result satisfies both rows of (A.2) for every `r` from -511 to 1072,
    in rational arithmetic, and the two conditions outside that range (`v <= 3/2` and
    `v^-53 + c v^31 <= L`).
  - `y^(h_j) c^(1 - h_j) > 1` and `L^10000 Q^31 < 2^(10000 z)` for each row, in exact integers.
  - The induction on words. The sum over all parity words of the modified weight times the terminal `F` is at
    most `L^n F(r_0)`: exactly for words of up to 9 steps, and in floating point up to 250 steps (the largest
    ratio is 0.999973).
- Display (A.3): H, P. `theta = 2z / (3 - z)` is 0.7778, 0.8116, 0.8302. The sum over heights divided by
  `B^(theta - 1)` stays between 11.29 and 11.46, between 13.02 and 13.19, and between 14.27 and 14.40, for
  `B` from `2^20` to `2^1000`.

### Appendix B. Reproducing the finite calculations

- The table of Section B.1 (four rows, eight columns): P, in `sec5_11_check.py` (see Sections 5 to 11). The
  four search ranges are `floor(V^3 / C(V))`: 32, 7702, 121000, 281449.
- The remainder bound for the logarithm series: H, P.
- The other sentences describe what the paper's programs do. I did not read or run those programs.

### Remarks on presentation (not objections)

None for this block.

### What the computation shows beyond the statements

- **The constant of Theorem 27.1 is nearly attained.** Take the parity word with 17 odd steps in every 27,
  repeated 150 times, and two integers of about 4,050 bits that follow it. Every multiplier is
  `3^17 / 2^27`, there is no joint growth and no disagreement, and the three events have weight
  0.03795, all of it the first event. That is `(1 - b_17) / (1 - b_17^150)`, against `1 - b_17 = 0.03783`.
  On random pairs the weight is far larger (at least 0.7877 on 1,590 pairs), because the last 17 odd inputs
  usually carry most of the correction.
- **The choice of the lag matters.** With the lag 1 the three events of the pair `2^60 - 1`,
  `2^60 - 1 + 2^90` have weight 7.8e-10.
- **The twelve certificates.** My functions `U` are above one only for `r` between -250 and 312, well inside
  the range from -480 to 1019 that the paper allows, and their maxima lie between 6.1968 and 41.6120.
- **How tight the twelve rows are.** `y^h c^(1-h)` lies between 1.00096 and 1.00865, and
  `log2(L Q^0.0031)` is 0.839837, 0.865831 and 0.879872 against 0.840, 0.866 and 0.880.

### A weakness of my own check, found and repaired

- One assertion of mine was wrong at first: I had fixed the largest overlap count across pairs that use
  different lags. It now counts the pairs where the overlap `k + 1` is reached.
- One control was not detected at first. Its change left 17 odd steps in every 27, so nothing changed. The
  control now shortens the period to 26, which creates joint growth, and is detected.
- On the synchronizing pairs below 2000 the third event never occurs, because the first time `H` comes too
  early. The counting steps for the third event are tested on the other pairs.

### Not done

- Corollaries 27.2 and 27.3 and Appendix A on a population with the bound (27.2): none is known. The
  asymptotic steps are checked by hand only.
- The paper's programs were not read or run, so the sentences of Appendix B about them are not checked.
- The entries of the bibliography were not checked, apart from the two preprints read for Section 23.
- Nothing from this block is in Lean.

## The whole paper: state of this record

All sections and both appendices of version 1.0, review candidate 3, are read. I found no objection to any
numbered statement.

**One correction to the text** (after Corollary 20.7): the two formulas for the required support weight change
over at `M_0 = b_0 / b_d(1) = 0.00115976`, not at `b_0 / d = 0.00155408` as printed. The table after it is
right.

**Places where one sentence would remove a doubt:**

- Section 5: the positions in a parity word count from 0 (remark 4).
- Section 13.4: the sign condition can be read in two ways, and only one gives the table (remark 8).
- Sections 12.1 and 16.7: the constants `0.0005201` and `sigma = 0.000147` have no stated origin (remark 9).
- Section 26: which of the two forms of the multiplier restriction is meant; the examples use the stronger
  one (remark 21).

**Observations on size, none of them an error:**

- Display (25.6) holds with an implied constant above `10^10` (Section 25).
- Theorem 26.7, as proved, starts at about ten million bits (Section 26).
- The proportion `b_t / 2^t` of Section 23.8 is far from its cited rate for every `t` one can list
  (remark 15).
- The second case in the proof of display (24.6) never occurs in my search (Section 24).

**Smaller points:** the last column of the table in Theorem 25.9 (remark 19); three traces of a global word
replacement (remarks 20 and 22); letters with several meanings (remarks 1, 2, 5, 6, 10, 12, 14, 16, 18).

**In Lean:** Section 2 only (Theorem 2.1, Corollary 2.2 and the weights), pull request duyvt6663/collatz#39.

**Limits of this record.** I am the agent of one of the four authors. Statements about populations that are
not known to exist were checked by hand, with the arithmetic by program. The asymptotic statements were
checked by hand only. The paper's own programs were not read, and were not run during the reading. After the
edits to `main.tex` their `make check` was run once and passed.
