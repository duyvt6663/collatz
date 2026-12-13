# Referee review of W04 ("When does a Collatz orbit first reach its minimum?", version 2)

Reviewer: independent referee (Claude), 2026-12-13. Read in full: W04 v2, W03 v2, the campaign playbook, E03 RESULT.md.
Sources opened: Tao arXiv:1909.03562 (LaTeX source and PDF), Mazur's ProofAtlas page, Bařina (Springer abstract and the DNB record),
Inselmann arXiv:2402.03276 (abstract), Shaik's polylog paper (abstract). Section 6 numbers recomputed with independent code.

## Verdict in plain words

1. The main argument (sections 2-4) holds up step by step. I found no wrong step. There are a few small gaps in how it is written, and each is easy to fix.
2. If it is right, it says this: for almost every starting number (counted the way Tao counts), the number of steps to the orbit's smallest value is about 10.43 x ln(start). The error is at most a constant times the square root of ln(start). It does not say that the smallest value is 1.
3. Every citation I opened says what the doc says it says. The equation numbers for Tao (Proposition 1.11, (1.19), (1.20), alpha = 1.001) are exact. One link is broken: the Bařina PDF link in W03.
4. The labels are honest ("candidate", "no priority claim", "open"). I cannot say whether the result is new. That needs a literature check before anyone calls it a result.
5. Section 5 mostly restates Tao's own section 3 in new words. The parity experiment in section 6 is reproduced exactly, but its distances sit at the level of pure counting noise, so it cannot detect anything. The fixed-cutoff question is still open, as the doc says.

## Step table (W04)

| # | Step | Mark | Reason |
|---|---|---|---|
| 1 | Every orbit has a minimum M(n) with a finite first time tau(n); D(1)=0 is consistent | VALID | The positive integers are well ordered; the formula at n=1 gives 0 anyway |
| 2 | Section 1 restates Tao Prop. 1.11 and (1.20) | VALID | Matches the source exactly (see the citation checks) |
| 3 | TV bounds the difference of E f for every [0,1]-valued f of the landing point, f may depend on the whole future | VALID | The landing point determines its future, so f(P_x(n)) is a function of P_x(n) |
| 4 | Both starts lie in [x^alpha, x^(alpha^3)] | VALID | The supports are [x^a, x^(a^2)] and [x^(a^2), x^(a^3)] |
| 5 | Under a uniform odd residue mod 2^h, bits 2..h are i.i.d. fair | VALID | Standard (Terras): lifts differ after r steps by 3^(A_r), which is odd |
| 6 | E Z^2 = O(h) by the maximal L^2 inequality | VALID | Doob's L^2 inequality for the centered sum of fair bits; the first bit adds O(1) |
| 7 | The log-uniform residue law is within O(2^h/(y ln y)) of uniform | VALID (minor GAP) | Integral comparison is correct, and 2^h = x^0.0693 << y. The doc should add one line saying how this TV error enters E Z and P(Z>0.001L): the cost is at most h x TV |
| 8 | Log identity ln(n_t/n) = -t d/2 + (A_t - t/2) ln 3 + E_t with 0 <= E_t <= t/(3x) before the first crossing | VALID | An odd step gives ln(3/2) + ln(1+1/(3u)); A_t ln3 - t ln2 = -t d/2 + (A_t - t/2) ln3 |
| 9 | The crossing happens by t_0 = floor(0.08L) on the good event | VALID | The coefficient is alpha^3 - 1 - 0.04 d + 0.001 ln 3 = -0.00741 < -0.007 (recomputed) |
| 10 | The first odd value z <= x arrives by step h | VALID | Otherwise the centered count drops by (h - t_0)/2 ~ 0.01L > 2Z = 0.002L |
| 11 | z = Tao's Pass_x(n) | VALID | Before the crossing every value is > x; after it only halvings remain, which stay <= x |
| 12 | Ordinary time = t + A_t; odd count = A_t | VALID | One shortcut odd step is two ordinary steps |
| 13 | Norm of ((t+A_t, A_t) - ln(n/z)/d (3,1)) <= C(Z + L/x) | VALID | Explicitly, the components are (A_t - t/2)(1 + 3 ln3/d) + 3E/d and (A_t - t/2)(1 + ln3/d) + E/d. So C = 1 + 3 ln3/d = 12.46 |
| 14 | No earlier value is below z, so M(n)=M(z), tau(n) = (time to z) + tau(z), b(n) = A_t + b(z), and D(n) - D(z) = the vector in step 13 exactly | VALID | The 3u+1 values exceed u > x, and the final halvings exceed z. The additivity is exact, including z = 1 |
| 15 | E\|g_H(n) - g_H(P_x n)\| = O(sqrt(L)/H + 1/L), including failed passages | VALID | g_H changes by at most min(1, \|Delta D\|/H); a failed passage lies inside the bad event, which costs at most 1 |
| 16 | One comparison: \|E g_H(N_{x^(a^2)}) - E g_H(N_{x^a})\| << sqrt(L)/H + 1/L + L^-c, with a constant independent of H | VALID | Triangle inequality through the two landing laws, and TV on the middle term. No independence is used |
| 17 | Chain indexing: x = y_j^(1/alpha) = y_(j-1) links N_(y_j) to N_(y_(j+1)), for j = 0..J-1 | VALID | Checked against Tao's statement. L_j = alpha^(j-1) ln Y |
| 18 | Summing with one fixed H = R sqrt(ln y_J) gives C_alpha/R + C_alpha (ln Y)^(-min(c,1)) | VALID | sum_j sqrt(L_j) <= sqrt(ln y_J)/(1 - alpha^(-1/2)), so C_alpha ~ 2000. The L^-c sum is a geometric series too, but C_alpha involves Tao's unspecified c, so it is not explicit |
| 19 | E g_H(N_Y) -> 0 as J -> infinity for fixed Y and R | VALID | D is bounded on the finite support and H grows |
| 20 | P(\|D(n)\| > R sqrt(ln n)) <= E g_H on shell J | VALID | n >= y_J, so R sqrt(ln n) >= H |
| 21 | Quantifier order: J -> infinity, then Y, then R | VALID | The final left side lim_R limsup_X does not depend on Y, so letting Y grow after taking limsup_X is legitimate |
| 22 | Section 4: from shells to all odd n <= X (factor alpha + o(1), and early shells are negligible) | VALID | Geometric shell weights; the bound for the last partial shell is correct |
| 23 | Even starts: tau(2^v u) = v + tau(u), b = b(u), a constant shift for fixed v, and the 2^-k tail of harmonic weight | VALID | All halving values exceed u. The harmonic share of multiples of 2^k is at most 2^-k |
| 24 | The headline statement lim_R limsup_X P(\|D\| > R sqrt(ln n)) = 0 (upper logarithmic density) | VALID, given steps 1-23 | This is tightness at the sqrt(ln n) scale. No limiting law, moments or natural density is claimed, correctly |
| 25 | "What is still missing": for each m and each fixed R, P(M=m, \|D\| <= R sqrt(ln n)) -> 0 would suffice by W03 | VALID | q_X(m) <= that quantity + P(\|D\| > R sqrt(ln n)); then let R grow |
| 26 | Section 5: on the good event M(n) = M(P_x n), so the laws of M along shells are Cauchy in TV and converge to a probability mu_Y on the positive integers | VALID, but mostly Tao's section 3 | In fact M(n) = M(P_x n) whenever T_x(n) < infinity, so the error per comparison is only O(x^-c + log^-c x) from (1.19)-(1.20); the local lemma is not needed. Tao's Theorem 3.1 also gives the tail mu_Y(m > N_0) << log^-c N_0. The doc should cite it |
| 27 | "If it is divisible by 3, it might have few predecessors" | VALID but understated | A multiple of 3 has no odd predecessor. Its only predecessors are 2^k m, a set of density zero |
| 28 | Odd failures through X number at least cX/(2k); partial summation gives shell weight >= (c/2k)(alpha-1) ln y - O(1) | VALID | n fails iff its odd part fails, and each odd part has at most k lifts with v < k. The boundary term is at most 1 |
| 29 | Given Mazur's supporting theorem: a counterexample makes mu_Y(M > V) >= c/k > 0, and mu_Y({1}) = 1 for one Y rules out counterexamples | VALID (conditional on ProofAtlas) | Failure is equivalent to M(n) > V because the verification below 2^71 is complete. The conditionality is labelled correctly |
| 30 | Section 6: in the block [2^j, 2^(j+1)) the first j shortcut bits are uniform, and the next 5 are determined | VALID | Complete residue system mod 2^j |

**W03 deductions (spot-checked because W04 builds on them):** the equivalent form of Tao's Theorem 1.3 is VALID. The summation by parts giving c ln X - O(1) is VALID, and positive lower natural density does imply positive lower logarithmic density. The decomposition p_X(V) = sum q_X(m) + p_X(B) is VALID, with the quantifiers in the right order. The short-path estimate (h = j - ceil(log2 m) - 1, values >= 2m, binomial odd count, Chebyshev O(1/j)) is VALID. The claim "all predecessors of a least counterexample have minimum m" is VALID.

## Citation checks

| Cited | What the doc says | What the source says | Verdict |
|---|---|---|---|
| Tao, Prop. 1.11, (1.19), (1.20), page 9 | alpha = 1.001; N_y log-uniform on the odd integers in [y, y^alpha]; d_TV(Pass_x(N_{x^a}), Pass_x(N_{x^(a^2)})) << log^-c x, with c absolute | Prop. 1.11 "Stabilisation of first passage" (the statement starts on PDF page 8, the equations are on page 9). alpha = 1.001 is eq. (1.18). "For sufficiently large x": (1.19) P(T_x(N_y) = inf) << x^-c for y = x^a, x^(a^2); (1.20) as quoted; implied constants absolute. Pass_x := 1 if no passage | Correct. The doc does not restate (1.19) but never needs it, because its own local bound covers failed passages |
| Tao, Thm 1.3 and the discussion after it (W03) | For every eps there is B_eps with limsup_X p_X(B_eps) <= eps | Remark 1.4 and its footnote: Thm 1.3 is equivalent to "for every delta there is C_delta with Col_min <= C_delta on a set of lower logarithmic density >= 1 - delta", with C_delta << exp(delta^-O(1)) | Correct, and the density type (lower, logarithmic) is right. Suggest also citing Thm 3.1, which gives P(Col_min > N_0) << log^-c N_0 uniformly in x |
| Mazur, ProofAtlas "Positive Lower Density of Collatz Predecessors" | A counterexample implies the failure set has positive lower natural density; Lean-checked | Supporting theorem: if any n never reaches 1, there are c > 0 and X_0 with at least cX nonconvergent starts below X for every X >= X_0. The main theorem needs 3 ∤ a. Lean build passed; the axioms are propext, Classical.choice, Quot.sound | Correct. W04 rightly uses the supporting theorem, not the 3 ∤ a predecessor theorem, for the least counterexample |
| Bařina verification | Verified below 2^71 | J. Supercomputing 81 (2025), DOI 10.1007/s11227-025-07337-0: "pushes the limit ... up to 2^71" | The claim is correct. **The link is broken**: d-nb.info/1370796994/34 returns "Kein Objekt vorhanden" (no object). Use the DOI or https://d-nb.info/1370796994 |
| Inselmann arXiv:2402.03276 | Controls typical shortcut trajectories down to power scales | Natural density; T^k tracks (sqrt3/2)^k m^(1 +/- eps) for k <= 6.952 log m, so T_min(m) <= m^eps for almost all m | Correct |
| Shaik, polylog paper | Time estimates at a growing target | Natural density: Col^l(n) < (log n)^9.99 f(n) with l = 10.428 ln n + O_f(sqrt(log n loglog n)) (manuscript, not refereed) | Correct, and directly relevant: it is the natural-density neighbour of W04's centring. It is worth stating how the two differ (actual minimum vs. a growing target; sqrt(ln n) vs. sqrt(ln n lnln n)) |

## Numbers (recomputed with python3; script at scratchpad/review_calc.py)

| Quantity | Doc | Recomputed |
|---|---|---|
| 3/ln(4/3) | 10.428 | 10.428178 |
| 1/ln(4/3) (odd count per ln n) | — | 3.476059 |
| ln2/ln(4/3) (odd count per log2 n) | 2.4094 | 2.409421 |
| alpha^3 - 1 - 0.04 d + 0.001 ln 3 | < -0.007 | -0.007406 |
| 2^h with h = 0.1 L | negligible against y | x^0.0693, against y >= x^1.001 |
| C_alpha for the sqrt series | "may be large" | 1/(1 - 1.001^-0.5) ≈ 2001 |
| Step-13 constants | C | 1 + 3 ln3/d = 12.46 (time), 1 + ln3/d = 4.82 (odd count) |
| Random-model spread of tau (renewal CLT, not claimed by the doc) | — | sd ≈ 16.42 sqrt(ln n); odd count sd ≈ 6.35 sqrt(ln n). E03 measures 15.82 (2^20) to 16.29 (2^100), consistent with the sqrt(ln n) window |
| Section 6, all four j | as listed | Reproduced exactly with independent numpy code: kept 483 / 14,444 / 472,541 / 14,566,793; TV between groups 0.099555 / 0.014850 / 0.002035 / 0.000429; j=25 TV from uniform 0.000417 (all), 0.000485 (kept) |
| i.i.d. noise floor of TV from uniform (32 cells, kept sample size) | — | 0.101 / 0.018 / 0.0032 / 0.00058. Every observed distance is at or below this floor, so the diagnostic has no detection power beyond pure counting noise |

## Honesty of labels

- "Candidate deduction for independent review", "No priority claim", "suggests", and "subject to review" are all used where they should be. The open fixed-cutoff question is labelled open in both W03 and W04. Nothing claims more than the argument shows.
- Two softenings are needed: (a) section 5's limit law is presented as part of a "second consequence", but it is essentially Tao's section 3 argument, so say so. (b) The "Reproduction" paragraph points to a local folder (collatz-solver) that public readers cannot reach. Publish the four files or mark them private.
- Before anyone calls the clock estimate a result, search the literature for a prior statement. It is a short corollary of Tao's Prop. 1.11, so it may have been stated before (in Tao's blog discussion, or in follow-ups by Inselmann, Shaik and others).

## Questions for the author

1. Section 2: how does the O(2^h/(y ln y)) TV error between the log-uniform and uniform residue laws enter E Z and P(Z > 0.001L)? One line (cost <= h x TV) would close step 7.
2. Section 3: is the result meant only qualitatively? With C_alpha ≈ 2000 and Tao's c not explicit, can you state the strongest explicit form, for example limsup_X P(\|D\| > R sqrt(ln n)) <= K/R with K given in terms of the step-13 constants and alpha?
3. Section 5: since M(n) = M(P_x(n)) whenever T_x(n) < infinity (not only on the good event), isn't the consecutive TV error just O(x^-c + log^-c x), with no local lemma? And does Tao's Theorem 3.1 give mu_Y(M > N_0) << log^-c N_0 directly?
4. Does mu_Y depend on Y? A pushforward bound gives TV(mu_Y, mu_Y') <~ delta/(alpha-1) when ln Y' = (1+delta) ln Y, and mu_(Y^alpha) = mu_Y. So mu_Y is a continuous periodic function of log log Y. Would Prop. 1.11 for a second, incommensurable alpha' (Tao says the choice of alpha "is not critical") force mu_Y to be constant? Please check this carefully; I have only sketched it.
5. Can the tightness be upgraded to the second-moment form, limsup_X E[min(1, \|D\|^2 / (R^2 ln n))] -> 0 with a rate 1/R^2, or does the cross term 2<D(z), Delta>/H^2 block it?
6. What exactly separates W04's statement from Shaik's natural-density theorem combined with Tao's Theorem 1.3? Could the minimum be attained much later than the time Shaik controls, by more than O(sqrt(ln n))?
7. For the "precise remaining question" (positive upper log weight on {M = m, \|D\| <= R sqrt(ln n)} for a fixed m > V), what mechanism do you have in mind? Tao's Remark 1.4 calls the fixed-cutoff form "likely almost as hard" as Collatz itself, and the window condition holds for almost all n anyway, so as stated it seems to add no leverage.
8. Section 6: since every distance is at or below the i.i.d. noise floor, should the section be shortened to a note, or replaced by a diagnostic that grows with j?

## Recommended next steps (ranked by expected value under the approach model)

1. **Split sections 2-4 into a tree of five named, checkable lemmas, then attack them.** The lemmas: (A) bit uniformity plus Doob; (B) crossing by t_0; (C) exact additivity D(n) - D(z); (D) one-step transfer; (E) chain and assembly. Send them to a referee from another model family. Formalize B, C and the even-start reduction in Lean: they are deterministic and short, and they become a reusable artifact. Run the prior-art search in parallel. This is the fastest way to falsify the central claim: one broken lemma kills it, and each lemma is small.
2. **Unit-test the local lemma numerically (cheap; falsifies algebra slips in minutes).** Use Python big integers with x = 2^40 to 2^400. Sample N_{x^alpha}, compute Pass_x, and check four things: (i) D(n) - D(z) equals the step-13 vector exactly; (ii) z = Pass_x(n); (iii) the crossing happens by t_0; (iv) the empirical P(Z > 0.001L) and E Z / sqrt(L). It reuses E03's code.
3. **Turn the clock into a dial with a cheap check.** Extend E03's Monte Carlo (GMP, 2^100 to 2^2000) and plot sd(D)/sqrt(ln n) for both components against the random-model limits 16.42 and 6.35, plus the constant offset (about 3.77). Every new scale is one more data point. A spread that keeps growing like sqrt(ln ln n) would contradict the random model, though not W04's theorem, which is about upper logarithmic density.
4. **Make the theorem quantitative.** Write the explicit tail K/R (question 2), then try to improve the exponent of R (question 5). It is "a number that can only improve", and each improvement can be checked against the lemma tree from step 1.
5. **Low priority: tidy section 5 and park the fixed-m question.** Cite Tao's Theorem 3.1, settle question 4 (does mu_Y depend on Y), and record the fixed-cutoff and fixed-m route in the failure log as "reduced, no mechanism". Tao's Remark 1.4 suggests it is close to the full conjecture, so it should not draw crowd effort until someone proposes a concrete mechanism.
