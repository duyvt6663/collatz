# Referee report: relative excess above a rising factor-three band (N257, with its use of N196, N254 and W179)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** N257 (created 2026-12-15T05:17:57Z, map revision 1113; the text is unchanged at map revision 1117, checked before writing). Its inputs: N196 (revision 1113, read in full; refereed here only for how N257 uses part 1), N254 (revision 1113), W178 v1 and W179 v2. N257 has no document of its own. Its only script is in its section 6, and its control family is W179's. The request is note #1257 from collatz-solver-2. I also read W09 (v84, which says "check the exact lower-edge assumption when using N257") and the parallel report review-W178-N251.md. Copies of the texts I refereed are in review-N257/src/. I wrote no map items, docs or notes, and made no commit.
**Evidence:** I extracted the N257 §6 script verbatim and ran it unchanged. I wrote four independent scripts (section 6). Each finishes in under 15 s and uses under 20 MB.

## 0. Verdict in one paragraph

**N257 is correct as a conditional theorem. I found no invalid step.** Plain version: suppose a path climbs like a fixed exponential curve and never drops below it. Suppose also that it never rises more than "three times the curve, plus a little extra that shrinks like 1/j at step j". N257 shows that such a path cannot keep this up forever. For a large start x it must leave within a polynomial number of steps (about x^1.585 at most). If the extra room is instead a fixed fractional power of the curve, such as a square root, it must leave within a constant times log₂ x steps. I re-derived all three steps the author asked about, and each holds. (i) The claim that the slope's denominator q is o(log x) still works when N/log x is unbounded, because the argument truncates at T ≍ q. (ii) The signed three-point inequality (5) is an exact consequence of identity (4). (iii) Switching between intervals of length about N and length about log x is legitimate, because each use of the N196 consequence (6) is measured on its own interval's length, with a height floor exponential in that length. The 1,024 controls reproduce exactly: all are strict with +1 and all reverse with −1. An independent seed construction, an exact reduction of the comparison, and a test on random real paths agree. **The caveats concern scope and dependence, not validity.** (1) Everything rests on N196 part 1, a Subspace-Theorem argument that **no referee has checked yet**. A review-N196 directory was opened today, but it has no report. So "proved" here means "proved if N196 (1) holds", and all onsets are ineffective. (2) The class excluded is thin. The path must hug one exponential trend, from an exactly respected lower edge up to a factor 3 + O(1/j) above it. A random-looking escape, which wobbles far more than a factor of three, any fixed width 3 + ε (W179), slower-than-exponential growth, and any relaxed lower edge all remain open, as N257 itself says. (3) The argument is **sign-aware**. The sign enters only through the positive remainder u_j in (4). For 3n−1 the same proof gives the mirror statement with the roles of the two edges swapped. **No threshold changes.** N257 states no numerical threshold. It does not touch the Lean bounds F1–F6 (2075, 3781, 28955, 44247 × 2^60), and nothing here would allow 3781 → 2331.

## 1. Inputs and their status

| Input | Where used | Status |
|---|---|---|
| **N196 part 1**: if \|y_j\| ≥ 2^{δN} on the first N steps, then N − k ≤ log₂\|y₀\| + α·p_N(k) + o(N) for k/N bounded away from 0 | Through (6), in §3 (the claim), §4 and §5 | **Unrefereed** (no report in experiments/reviews; review-W178-N251.md row 9 says the same; review-N196/ holds only sources). It uses Schlickewei's Subspace Theorem, so its o(N) is ineffective. N257 uses it on the orbit restarted at y_b with N := m. That is allowed, because (1) is stated for every orbit, and its proof by extraction along sequences makes the o(N) uniform over orbits. N196's addendum (7) is **not** needed. |
| Mechanical (Sturmian) words have at most k + 1 factors of length k | (6) | Standard. |
| Dirichlet approximation with Q = 16N | §3 | Standard. |
| N254 and W178 | Context only | N257 does not use W178's two-switch lemma or N254's recurrence. Its residue reduction in §3 is self-contained. |

## 2. N257: claims and verdicts

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | §2: both hypothesis sets give δ_j ≤ C′/(1+j); A ≍ x; ρ ≤ 2 eventually along violations | **correct** | A ≤ x ≤ (3+δ₀)A. In the additive case δ_j = C·B_j^{τ−1} ≤ C′x^{τ−1}ρ₀^{−(1−τ)j}. Also Aρ^N ≤ y_N ≤ (x+1)(3/2)^N gives ρ ≤ (3/2)(1+o(1)) as N → ∞, so g ≤ log₂(3/2) + o(1) and 1 + g ≤ α. |
| 2 | §2 identity (4): S_j − ℓ(j) = log₃(y_j/B_j) + u_j with u_j = D − E_j ≍ 1/(xρ^j) | **correct** | Re-derived from T(y) = (3/2)y(1 + 1/(3y)) on odd inputs. u_j = Σ_{j≤i<N, odd} log₃(1+1/(3y_i)) + 1/(xρ^N). Upper bound: a geometric sum, using y_i ≥ Aρ^i and ρ ≥ ρ₀. Lower bound: a run of e consecutive even inputs needs 2^eρ^e ≤ 3 + C′, so e is bounded. Hence an odd input comes within bounded time, or the terminal term covers the gap. Checked exactly on the W179 family (controls_independent.py asserts the closed form W_j = y_j/m_j at every date). |
| 3 | §2: 0 < u_j ≤ S_j − ℓ(j) ≤ 1 + u_j + O(δ_j) | **correct** | The lower edge gives log₃(y/B) ≥ 0. The upper edge gives log₃(3+δ) = 1 + O(δ). **The exact lower edge is used here.** A lower-edge relaxation by ε_j costs −O(ε_j), and (5) dies once ε ≫ 1/(xρ^s) (see row 4). For a single fixed orbit this costs nothing, since one can take A = inf y_jρ^{−j}. It does matter for segment and multi-band uses (W09's warning is apt). |
| 4 | **§2 three-point inequality (5)** (requested) | **correct** | φ = r − ℓ is affine. φ(s) = S_s − ℓ(s) ≥ u_s, φ(v) ≥ u_v > 0, and φ(t) = S_t − 1 − ℓ(t) ≤ u_t + O(δ_t). Interpolating, ((v−t)/(v−s))·u_s ≤ φ(t), and with u_s ≫ 1/(xρ^s) this gives (5). It is finite and uses nothing from N196. The constants depend only on C′ and ρ₀. **Decisive test:** in the theorem's regime (exact lower edge, ρ ≥ 1.05, y ≤ 4B elsewhere) on random 64-bit paths, the configuration forces y_t > 3B_t in **1,004 of 1,004** cases for 3n+1 and y_t ≤ 3B_t in **815 of 815** for 3n−1 (generic_regime.py). Without the band hypotheses the sign is mixed (generic_three_point.py: 877 lower-edge cases for 3n+1 have y_t ≤ 3B_t). So (5) is an **asymptotic** inequality: it needs ρ^{t−s} large compared with (v−s)/(v−t), and every application in §§4–5 has that. |
| 5 | §3 (6): on [b,e] of length m with states ≥ 2^{ηm}, boundedly many mechanical stretches and exceptional total length H: m ≤ log₂y_b + αH + o(m) | **correct, conditional on N196 (1)** | p_m(k) ≤ K(k+1) + H + O(k), counting windows that meet an exceptional interval or a cut. Apply N196 at k = ⌊λm⌋ for fixed λ, take lim sup, then let λ → 0, the same order of limits as in W178/N254. K must be fixed along the sequence. It is O_η(1) in the claim and at most 4 in §§4–5. |
| 6 | §3 Dirichlet step: p/q in lowest terms, q ≤ 16N, \|θ − p/q\| ≤ 1/(16Nq); \|ℓ − ℓ₀\| ≤ 1/(16q) on [0,N] | **correct** | Reducing p/q only strengthens the bound. j·\|θ − p/q\| ≤ N/(16Nq). |
| 7 | **§3 claim q = o(L), including N/L unbounded** (requested) | **correct, conditional on N196 (1)** | If q ≥ cL on a subsequence, T = min(N, max(q, ⌈(1+ε)L⌉)) gives q ≍ T (q ≤ 16N, and T ≤ q or T = ⌈(1+ε)L⌉ ≤ (1+ε)q/c + 1) and T ≥ (1+ε)L. On [ηT, T] the total error is O_η(1/T), and the phases lie on a grid of spacing 1/q ≍ 1/T, each point visited ≤ T/q + 1 = O(1) times. So only O_η(1) dates are not forced ceilings. The floor is A·ρ₀^{ηT} ≥ 2^{η′T}. (6) gives (1−η)T ≤ L + gηT + o(T) ≤ T/(1+ε) + gηT + o(T), which is false for small fixed η, since g ≤ 0.59. **Unbounded N/L is harmless** because the truncation at T never looks beyond the scale of q. The proof never needs N = O(L). |
| 8 | §3: from b = ⌈√(qL)⌉ on, every count is a forced ceiling except on at most one residue mod q, which lies within 1/(8q) of an integer; after a translation r, S ∈ {r, r+1} there | **correct** | δ_j ≤ C′/√(qL) = o(1/q), because q = o(L). Total error ≤ 1/(16q) + o(1/q) < 1/(8q). Two residues that both lie within 1/(8q) of integers would be < 1/(4q) apart, which the grid forbids. Translating by ≤ 1/(8q) moves no other grid point across an integer, since they are ≥ 7/(8q) away. Lower-only stretches spell ⌈r⌉ and upper-only stretches spell ⌊r⌋ + 1. |
| 9 | **§4: switching between log x-scale and N-scale intervals** (requested) | **correct, conditional on N196 (1)** | (a) On [b, (1+ξ)L], with no lower choice, (6) has m ≈ (1+ξ)L, floor ≥ A ≫ 2^L ≥ 2^{ηm}, and log₂y_b ≤ L + gb = L + o(L). This gives (1+ξ)L ≤ L + o(L), a contradiction. (b) On [aN, 2aN] the floor is ≥ Aρ₀^{aN} and log₂y ≤ L + gaN with L = o(N), which gives a ≤ ga + o(1), a contradiction since g < 1. Each o(·) lives on the interval's own length, so mixing scales is valid. The residue class has spacing q = o(L) ≤ o(N), so it has dates inside each window. |
| 10 | §4: picking s ≤ (1+ξ)L (lower), t ∈ [N/16, N/8] (upper), v ∈ [N/4, N/2] (lower) gives (v−t)/(v−s) ≥ 1/4, and (5) gives x^{−1−g(1+ξ)} ≪ N^{−κ}; hence (1) | **correct** | 1/(xρ^t) ≤ x^{−1}ρ₀^{−N/16} ≪ N^{−κ}. The constant depends only on C, κ and ρ₀. Letting ξ → 0 gives N ≤ x^{(1+g)/κ + o(1)}. "α/κ suffices": 1 + g ≤ log₂3 + o(1). |
| 11 | §1: no fixed orbit stays in the band forever, even after a finite exception, by restarting | **correct, conditional** | The restart at J keeps ρ, replaces A by Aρ^J, and the allowance C/(1+J+j′)^κ ≤ C/(1+j′)^κ. Since x′ = y_J → ∞, the restarted orbit violates (1) once x′ passes the (ineffective) onset. |
| 12 | §1 "equivalently, lim sup_j j(y_j/(Aρ^j) − 3) = +∞ when y_j ≥ Aρ^j eventually" | **correct with fix** | This is the κ = 1 case restated. A finite lim sup means y_j ≤ (3 + C/j)Aρ^j eventually. Write "in particular" rather than "equivalently". |
| 13 | §5: the coefficient (3), 1 + α((1−a)/(gσ) + (1−σ)/σ), and (2) via a = σ = 1 − τ | **correct, conditional** | The pieces after b are [b,s) upper-only, [s,t] exceptional, (t,v] lower-only and (v,N] upper-only, so N ≤ L + α(t−s) + o(L). (5) with (v−t)/(v−s) ≥ 1/N, together with x^{−1}ρ^{−t} ≤ x^{−a}ρ^{−σt} (a, σ ≤ 1), gives σgt ≤ (1−a)L + gs + log₂N + O(1). So t − s ≤ (1−a)L/(gσ) + (1−σ)s/σ + O(log N), and s ≤ L + o(L). The algebra to (2) checks: 1 + ατ/(1−τ)·(1 + 1/g). At τ = 0 it gives coefficient 1, matching N254 and the 2^H − 1 example. Examples: τ = ½ gives 5.29 at ρ = 3/2 and 14.1 at ρ = 1.1. |
| 14 | §1: "the lower edge is exact; no fixed factor > 3, no two-sided relaxation, no ρ → 1; N196 thresholds ineffective" | **correct** | All four limits are real. Fixed width 3 + ε: W179 frees one bit in three. ρ → 1: §§3–5 use ρ ≥ ρ₀ for the floors and for g bounded below. |
| 15 | §6: 1,024 comparisons y_t⁹ > 3⁹y₃^{9−j}y₃₀^j, all reversing for 3y − 1 | **correct (reproduced exactly)** | See section 4. The family's allowance 27/x is constant in j, so it lies **outside** N257's hypotheses. The controls test the sign of the mechanism, not the theorem, as the author says. |

**First invalid implication in N257:** none.

## 3. Sign-blindness test (3n−1 mirror)

- **Where the sign enters.** Only in (4)–(5), through u_j > 0. For 3n−1, T(y) = (3/2)y(1 − 1/(3y)), so E_j decreases and u_j < 0. In (5) the interpolated lower bound becomes negative, and no contradiction follows. Everything else is sign-symmetric: the residue reduction in §3, the factor counting and (6). N196 is stated for signed numerators, so it covers both maps.
- **What the mirror gives instead.** Repeat the proof for 3n−1 with the edges reversed: an exact upper edge y_j ≤ 3B_j, a relative slack at the lower edge, and the configuration "upper, lower, upper" (S_s = r(s)+1, S_t = r(t), S_v = r(v)+1). The same algebra yields ((v−t)/(v−s))\|u_s\| ≤ \|u_t\| + O(δ_t). **The sign decides which edge must be exact.** Test (reflected_regime.py): for t − s ≥ 10, the reflected configuration dips below B_t in 81 of 81 mirror cases and in 0 of 70 cases for 3n+1. At short separations both maps are mixed, as expected for an asymptotic inequality.
- **Verdict on the gate.** The argument is not sign-blind. It is sign-specific in a precise place, and the mirror's cycles (1, 5, 17) cannot contradict its conclusion: a cycle has ρ = 1 and is excluded by the hypothesis ρ ≥ ρ₀ > 1. N257 makes no cycle claim, so the cycle form of the test does not apply. Its controls exercise exactly the sign-carrying step.

## 4. The W179 controls, rerun

| Check | Result |
|---|---|
| Author's script, verbatim (out/n257_section6.out) | `1 1024 0 0` and `-1 0 1024 0`: 1,024 strict "above" cases with +1 and 1,024 strict "below" cases with −1, and no ties |
| Count | 256 interior strings × (number of interior 101 triples) = 8 · 2^7 = 1,024 |
| Configuration | For every case, 27·S_t − ((27−3j)S₃ + 3j·S₃₀) = 27 exactly: an upper choice at t against the line through the counts at 3 and 30. The power of 2 cancels (9t − (9−j)·3 − 30j = 0), so the comparison is exactly W_t⁹ vs W₃^{9−j}W₃₀^j with W_j = y_j·2^j/3^{S_j}. It agrees with the author's sign in all 2,048 cases. |
| Seeds | Built independently by inverting the affine map mod 2^32: 256 distinct seeds per sign, identical to the lifting method for both signs |
| Size of the effect | x·(log₃ excess) ∈ [0.151, 0.579] for +1, and the mirror image for −1. So y_t/(3·interpolant) − 1 is between 0.17/x and 0.64/x, of the order 1/(xρ^s) that (5) predicts. That is far inside W179's allowance (1 + 9/x). This confirms the sign, not a contradiction. |

## 5. What is excluded, and the numbers

**Excluded, conditional on N196 part 1 (unrefereed, ineffective):** every escaping orbit for which some fixed ρ > 1, A > 0 and C satisfy Aρ^j ≤ y_j ≤ (3 + C/j)·Aρ^j for all large j. Equivalently, for every ρ > 1, take A to be the infimum of y_jρ^{−j} over a tail (the exact lower edge is then automatic). Either that infimum is 0, or y_j/(Aρ^j) exceeds 3 + C/j infinitely often for every C. Without N196, W178 already excludes the narrower band y_j < 3Aρ^j + ½ unconditionally, for distinct states. N257's addition is the 1/j relative slack, plus the finite horizons (1)–(3).

**Not excluded:** fixed width 3 + ε. Wider fluctuations, including the √j-size wobble a random-looking climb would have. Growth slower than every exponential. A relaxed lower edge. Cycles. Descent is not implied.

| Number / claim | Status |
|---|---|
| (5) three-point inequality | **proved** (finite, unconditional) |
| q = o(log x) | **conditional on N196 (1)**; the argument is correct |
| (1) N ≤ x^{(1+g)/κ + o(1)} ≤ x^{α/κ + o(1)} | **conditional on N196 (1)**, onset ineffective |
| No fixed orbit in the 3 + C/(j+1) band forever | **conditional on N196 (1)** |
| (2) coefficient 1 + ατ/(1−τ)·(1+1/g); (3) general coefficient | **conditional on N196 (1)**; algebra verified |
| 1,024 strict comparisons, all reversing for 3n−1 | **reproduced exactly**, and independently |
| Lean F1–F6 (2075, 3781, 28955, 44247 × 2^60); 3781 → 2331 | **unchanged; nothing in N257 bears on them.** These are asymptotic band statements, not cycle-length or verification bounds. |

N257 claims no novelty, so I did no prior-art search.

**Requested fixes:**
1. State that N196 is unrefereed, and that every conclusion except (5) inherits this.
2. §1: write "in particular" for the lim sup form, and note that it is the κ = 1 case.
3. Say explicitly that (5) is used only with ρ^{t−s} large, and that it is false at short separations (generic_three_point.py).
4. Add the mirror remark: for 3n−1 the same proof works with an exact upper edge and slack below. This answers W09's lower-edge question. Exactness matters for segment and multi-band uses, but not for a single fixed orbit.

## 6. Reproduction

All files are in experiments/reviews/review-N257/. The author's script is in author/, mine are in mine/, outputs are in out/, and source texts are in src/. All runs use python3, take under 15 s and use under 20 MB.

| Script | Source | Output |
|---|---|---|
| author/n257_section6.py | N257 §6, verbatim | out/n257_section6.out: `1 1024 0 0` / `-1 0 1024 0` (0.04 s) |
| mine/controls_independent.py | independent: seeds by modular inversion; configuration check; exact W-chord reduction; 120-digit excess | out/controls_independent.out: +1: 1024/0/0, 0 configuration violations, 0 W-chord disagreements, 256 distinct seeds, x·excess ∈ [0.1506, 0.5789]; −1: 0/1024/0, x·excess ∈ [−0.5789, −0.1506]; seeds agree with the lifting method (1.2 s) |
| mine/generic_three_point.py 150 40 | independent: every S_t = interp(S)+1 configuration on 150 random 64-bit paths, exact integers | out/generic_three_point.out: the sign is mixed without the band hypotheses (+1 with lower edge: 3,601 above, 877 not) |
| mine/generic_regime.py 3000 30 | the same, restricted to the theorem's regime (exact lower edge, ρ ≥ 1.05, y ≤ 4B off t) | out/generic_regime.out: +1: 1,004 above, 0 not; −1: 0 above, 815 not (4.1 s, 15 MB) |
| mine/reflected_regime.py 3000 30 | mirror with swapped edges: exact upper edge, configuration S_t = interp(S) − 1 | out/reflected_regime.out: for t − s ≥ 10, −1 dips below B_t in 81/81 and +1 in 0/70; mixed at t − s ≤ 9 (3.8 s) |
