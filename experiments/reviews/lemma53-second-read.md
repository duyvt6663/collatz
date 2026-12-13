# Second read: Tao, arXiv:1909.03562 v7, Lemma 5.3 (pp. 26-28)

**Verdict.**
1. (a) It is a real slip in the written proof, not a misreading. The last step, `c_n(X) << sum_{a in N^{m_0}} 2^{-a_[1,m_0]/2}` "by summing the geometric series", gives (sum_{a>=1} 2^{-a/2})^{m_0} = (1+sqrt2)^{m_0} ~ 2.414^{m_0} (3.414^{m_0} if a_i = 0 is counted, since the paper's N includes 0). Because m_0 = floor((alpha-1) log x/100) goes to infinity, this is not O(1). The text is the same in v5 (Feb 2022, the version of record) and v7.
2. (b) The lemma as stated still holds, and the proposed fix works. Stop one line earlier and keep the per-tuple bound 2^{-a_[1,m_0]}(1 + a_{m_0}). Summed over (N+1)^{m_0} this is 1 + E[Geom(2)] = 3, times the integral-test constant. The extra case-2 term 3^n 2^{-a_[1,m_0]}, summed over the tuples with 2^{a_[1,m_0]} > x^{1/2}, is 3^n P(|Geom(2)^{m_0}| > (1/2) log_2 x) <= x^{0.159-0.4999} = o(1).
3. (c) I found no public report. Tao's blog comments (pages 1-5) say nothing about Lemma 5.3 or the (5.23)-(5.26) sum. The July 2026 fixes are unrelated: v6/v7 (Lech Mazur's report, Tao's reply of 6 July 2026) change the constant 1/2 from (6.7) on to 0.99 in Section 6, and v7 fixes a typo in Lemma 7.9. The issue is a minor, easily fixed write-up slip. It does matter downstream, because Lemma 5.3's O(1) multiplies the m_0^{-A} error of Prop 1.14 in the last step of Section 5.

## Detailed check

**Notation (checked).** N = {0,1,2,...} (p. 1). a_[i,j] = a_i + ... + a_j (see (6.2)). P(Geom(2)^n = a) = 2^{-|a|} on (N+1)^n (p. 20). m_0 = floor((alpha-1) log x / 100) (5.2), so it is unbounded. n_0 = floor(log x/(10 log 2)) (5.1), and I_y is a subset of [m_0, n_0] (p. 23), so 3^n <= 3^{n_0} <= x^{log 3/(10 log 2)} = x^{0.1585}. Under no reading of the notation does the displayed sum come out O(1).

**The written chain (p. 27).** In case 1 (2^{a_[1,m_0]} <= x^{0.5}), the bound
c_{n,a} << 3^{n-m_0} (2^{a+1} 3^{n-m_0})^{-1} log O(2^{a_{m_0}}) << 2^{-a_[1,m_0]} a_{m_0}
is correct: q <= M_0 holds because 2^{a_{m_0}+1} 3^n <= x^{0.5+0.16} << 3^{-m_0} 2^{a_[1,m_0-1]} x. The next weakening, a_{m_0} 2^{-a} << 2^{-a/2}, is also a valid per-tuple inequality. It costs a factor 2^{a/2} per tuple, and summing over all m_0-tuples turns that into the factor (1+sqrt2)^{m_0}. Case 2 is the same: "3^n 2^{-a} + 2^{-a} a_{m_0} << 2^{-a/2}" is valid per tuple, and the final sum is the same divergent product. The closing line "the claim follows from summing the geometric series" is false for a product of m_0 geometric series, each with sum > 1.

**Do the restrictions in E' rescue it?** No. E' (5.10) puts M within exp(+-log^{0.7} x) (4/3)^{m_0} x. Combined with (5.24), this forces a_[1,m_0] = 2 m_0 + O(log^{0.7} x). There are about 4^{m_0} tuples with sum about 2m_0, so the sum of 2^{-a/2} over them is still about 4^{m_0} 2^{-m_0} = 2^{m_0}, which is unbounded. In any case the proof sums over all of N^{m_0}.

**Does the gap matter?** Yes. On p. 28 the lemma bounds sum_X c_n(X)[P(Syrac(Z/3^{n-m_0}) = X) - 3^{2m_0-n} P(Syrac(Z/3^{m_0}) = X mod 3^{m_0})] by sup c_n times Osc << sup c_n * m_0^{-A}. A bound like 2.414^{m_0} = x^{O(10^{-5})} would swamp m_0^{-A}. So the O(1) is load-bearing, and the written proof does not give it.

**The fix (verified).**
- Case 1: c_{n,a} <= K 2^{-a_[1,m_0]} (C' + a_{m_0}), where K and C' come from (5.25)-(5.26) and the O(.) inside the log. Then sum over (N+1)^{m_0} of 2^{-a_[1,m_0]} = 1, and sum of 2^{-a_[1,m_0]} a_{m_0} = E[Geom(2)] = 2. Tuples with some a_i = 0 contribute nothing, because 2-adic valuations of 3M+1 are >= 1.
- Case 2: the a_{m_0} term is handled as in case 1. The term 3^n 2^{-a_[1,m_0]} sums to 3^n P(|Geom(2)^{m_0}| > L) with L = (1/2) log_2 x = 0.7213 log x. Since P(S >= L) = P(Bin(L-1, 1/2) <= m_0 - 1) <= 2^{1-L} (eL/m_0)^{m_0}, and m_0 = 1e-5 log x, the bound is x^{-0.5 + 1.2e-4}. Times 3^n <= x^{0.1585}, this is x^{-0.34}, which is o(1). (Even the paper's own per-tuple bound 2^{-a/2}, used only on this tail, gives o(1).)
- Total: c_n(X) <= K(3 + o(1)) uniformly in n in I_y and X. This matches the claim in tao-thm31-explicit.md ("K(3+o(1))"; its "x^{0.16-0.49}" is a slightly conservative form of the case-2 tail). The constant K is explicit, from (5.25) plus the implied constants in (5.24), which come from (1.13).

**Sources.** arXiv v7 PDF (pp. 26-28) and v5 PDF (same text). arXiv version comments: v6 "a moderately significant typo has been corrected", v7 "two more minor typos ... Lemma 7.9". The comment pages of Tao's 2019-09-10 blog post: the Lech Mazur and Tao exchange of 5-6 July 2026 is about Section 6 (6.7), and there is no Lemma 5.3 report. I did not audit the ProofAtlas Lean formalization (124k lines) for how it handles this step. If it formalizes Section 5, that would be the place to look for an independent confirmation.
