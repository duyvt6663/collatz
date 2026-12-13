# Can Tao's Theorem 3.1 be made explicit at the cutoff $2^{71}$?

*Written 2026-12-13 from a full read of Tao, "Almost all orbits of the Collatz map attain almost bounded values",
arXiv:1909.03562 v7 (Forum Math. Pi 10 (2022) e12). Page numbers are those of arXiv v7. Arithmetic: python3, script
reproduced in the appendix. Nothing here is a new theorem; each claim is labelled DERIVED (checked line by line here),
ESTIMATE (order of magnitude, not a proof) or OPEN.*

## In plain words

Tao proved that almost every starting number eventually drops below any bound you like, and his Theorem 3.1 says how
fast the leftover share shrinks: the share of starts whose orbit never drops below $B$ is at most
$C(\log B)^{-c}$ for some fixed numbers $C$ and $c$ that the paper does not write down. Every start below $2^{71}$ is
known to reach 1 (Bařina 2025), so if we could write down $C$ and $c$ and the bound at $B=2^{71}$ came out below 1, we
would have a proven positive share of numbers that reach 1. We checked every step of the proof. The good news: no step
is ineffective; every constant can in principle be computed. The bad news: the proof only starts to say anything once
$\log B$ is astronomically large (at least $10^{5}$ with Tao's own parameters, really far more), while
$\log 2^{71}\approx 49.2$. Below that size the bound is automatically larger than 1. So the explicit bound at $2^{71}$ is
**vacuous**, by many orders of magnitude, and no sharper bookkeeping of this proof can fix that. A new argument for small
scales would be needed.

## 1. The theorem (DERIVED: quoted from the paper)

**Theorem 3.1** (p. 16, "Alternate form of main theorem"; the displays are unnumbered; the proof, pp. 17-18, contains
(3.1)). For $N_0\ge 2$ and $x\ge 2$,
$$\frac{1}{\log x}\sum_{N\in 2\mathbb N+1\cap[1,x]:\ \mathrm{Syr}_{\min}(N)>N_0}\frac1N\ \ll\ \frac{1}{\log^c N_0},$$
or equivalently $\mathbf P\big(\mathrm{Syr}_{\min}(\mathbf{Log}(2\mathbb N+1\cap[1,x]))\le N_0\big)\ge 1-O(\log^{-c}N_0)$.
By (1.2) (p. 4), p. 17 adds $\mathbf P\big(\mathrm{Col}_{\min}(\mathbf{Log}(\mathbb N+1\cap[1,x]))\le N_0\big)\ge 1-O(\log^{-c}N_0)$
for all $x\ge2$. Here $c>0$ is "absolute" and $\ll$ hides an absolute constant (Section 2, p. 13: $c$ may change from
line to line). Remark 1.4 (p. 3) restates this as $C_\delta\ll\exp(\delta^{-O(1)})$; footnote 3 (credited to Ben Green)
is the idea we are testing.

**How it is proved** (pp. 17-18). Only Proposition 1.11 (p. 8-9) is used:
(1.19) $\mathbf P(T_x(\mathbf N_y)=\infty)\ll x^{-c}$ for $y=x^\alpha,x^{\alpha^2}$, and
(1.20) $d_{TV}(\mathrm{Pass}_x(\mathbf N_{x^\alpha}),\mathrm{Pass}_x(\mathbf N_{x^{\alpha^2}}))\ll\log^{-c}x$, with $\alpha=1.001$
(1.18). One gets $\mathbf P(B_{x^\alpha})\ge\mathbf P(B_x)-O(\log^{-c}x)$ at every scale and telescopes from $y\approx N_0^{1/\alpha}$
up to $x$:
$$\mathbf P(\mathrm{Syr}_{\min}(\mathbf N_x)>N_0)\ \le\ \sum_{j\ge1}C_{20}\,(\alpha^{j}\log y)^{-c}+O(y^{-c})\ \le\ \frac{\alpha^{2c}}{1-\alpha^{-c}}\,C_{20}\,\log^{-c}N_0+\dots$$
So **$c$ in Theorem 3.1 is the $c$ of (1.20)**, and $C_{3.1}\approx C_{20}\,\alpha^{2c}/(1-\alpha^{-c})$ (the final covering
of $[1,x]$ by intervals $[y,y^\alpha]$ and the switch from Syracuse to Collatz cost only a factor about 1).

## 2. Constant table

Status: **E** = explicit (a number can be read off now); **EP** = explicit in principle (the proof is constructive; how
to compute is given); **I** = ineffective. No entry is I.

| Constant | Where defined | Status | Value or how to compute |
|---|---|---|---|
| $\alpha$ | (1.18), p. 8 | E | $1.001$ (any $\alpha$ up to about $1.01$ works in the (1.19) argument as written) |
| $c, C$ in Thm 3.1 | p. 16; proof pp. 17-18 | EP | $c=c_{1.20}$; $C\approx C_{20}\alpha^{2c}/(1-\alpha^{-c})$. Telescoping factor $\alpha^{2c}/(1-\alpha^{-c})=5005$ at $c=0.2$, $2004$ at $c=0.5$ |
| Lemma 2.2 constants ($c$, implied constant) | p. 15-16 | EP | Depend on the law of $v$ through a continuity/compactness step ($\lvert M(i\vec t+\vec\lambda)\rvert\le1-c$ off 0) and a Taylor remainder. For Geom(2), Pascal and Hold the moment generating function is closed-form, so both are computable by rigorous interval arithmetic. Example: Chernoff lower tail of Geom(2), $\mathbf P(\lvert\mathrm{Geom}(2)^n\rvert\le1.9n)\le e^{-I n}$ with $I=\sup_\lambda[\log(2e^\lambda-1)-1.9\lambda]=0.002633$ |
| $c_0$, $c_1$ in Prop 1.9 | (1.11)-(1.12), p. 6; proof §4, pp. 18-20 | E | Proof is counting: error $\ll 2^{-n'}\binom{n'}{n}$. With $n'=3n$ (as used in §5): $c_1\approx 3(H(1/3)-1)\to 0.245$ bits per step ($H$ = binary entropy) |
| $c$ in (1.19) | p. 9; proof pp. 20-21 via (5.5) | E | $n_0=\lfloor\log x/(10\log2)\rfloor$ (5.1); error $e^{-I n_0}=x^{-I/(10\log 2)}=x^{-0.00038}$ plus $x^{-0.0245}$ from Prop 1.9. At $x=2^{71}$: $x^{-0.00038}=0.98$ |
| $m_0$ | (5.2), p. 20 | E | $\lfloor(\alpha-1)\log x/100\rfloor=\lfloor10^{-5}\log x\rfloor$. **Zero unless $\log x\ge10^5$** |
| Exponents $0.6, 0.7, 0.8$ | (5.9)-(5.11), pp. 22-23 | E | Free choices; need $1/2<0.6<0.7<0.8<1$. They fix $c_{1.20}\le0.2$ as written; retuning can push $c$ towards $1/2$, not past it (the first-passage time fluctuates by about $\sqrt{\log x}$) |
| $c$ in (5.12) | p. 23 | E | $\log^{-10}x$ from $n_0\,e^{-c\log^{0.2}x}$ (Lemma 2.2) |
| Window error in (5.16) and $\#I_y$ | pp. 23-24, 26 | E | The share of $\log\mathbf N_y$ in the excluded edge layers: $2\log(4/3)\log^{0.8}x/((\alpha-1)\log y)\ge 575\,\log^{-0.2}x$. This is a real probability, not slack. $I_y$ is non-empty only when $\log x>6.3\times10^{13}$ |
| Lemma 5.3 constant | p. 26-28 | EP (after a fix) | See "A slip" below. Correct bound: $c_n(X)\le K\,(3+o(1))$ with $K$ the integral-test constant of (5.25)-(5.26) |
| $C_{20}$, $c_{1.20}$ | p. 9; §5, pp. 22-28 | EP | Sum of the four errors above plus Prop 1.14 at $m=m_0$. As written $c_{1.20}=0.2$ and $C_{20}\ge575$ (window term alone) |
| Reduction to $0.9n\le m\le n$ | (6.1), p. 28 | E | Telescoping in $m$; loses a factor about $\sum_k (0.9^k m)^{-A}$ |
| $C_A$ in (6.2)-(6.3) | p. 29 | EP | Need $n^2\,n^{-c\,C_A}\le n^{-A-1}$, so $C_A\ge(A+3)/c$ with $c$ the Lemma 2.2 constant for Geom(2) |
| $A'$ in (6.11) | pp. 31-33 | EP | Need $-2A'+C_A^2\log 2\le-2A-4$, so $A'\ge A+2+C_A^2(\log 2)/2$ |
| 3-adic separation, Cor. 6.3 | p. 32 | E | Uses $\log^2 2/(4\log\tfrac43)=0.4175<0.99\log 2=0.6862$; needs $n$ large in terms of $C_A$ (explicit) |
| $\varepsilon$ (black/white threshold) | (7.9), p. 35 | EP | "Sufficiently small", $<1/100$. Needed so that the separation $\tfrac1{10}\log\tfrac1\varepsilon$ of Lemma 7.4 (p. 36) exceeds the $O(1)$ overshoot distance used in (7.50)-(7.51). At $\varepsilon=1/100$ the separation is $0.46<1$, so $\varepsilon$ must be far smaller (see §3) |
| White-point gain | Lemma 7.2, p. 35 | E | $\lvert f\rvert=\cos(\pi\theta)\le\cos(\pi\varepsilon)$; paper uses $e^{-\varepsilon^3}$, $e^{-c\varepsilon^2}$ also works ($c\approx\pi^2/2$) |
| Hold law | Lemma 7.6, pp. 42-43 | E | Mean $(4,16)$; mgf closed-form via (7.30). Overshoot of its $l$-part over a level: $\mathbf P(\le3)=0.19$, $\mathbf P(\le10)=0.48$, $\mathbf P(\le15)=0.62$ (stationary renewal formula, computed) |
| Lemma 7.7 constants | p. 43-44 | EP | From Lemma 2.2 for Hold |
| $\gg1$ in (7.50)-(7.51), (7.59) | pp. 48, 51 | EP | A lower bound $p_W$ on the chance the first exit point is white; computable from the overshoot law and Lemma 7.4 |
| $C_{A,\varepsilon}$ (start of the induction) | Prop 7.8, p. 45 | EP | Case 2 (pp. 46-48) needs $A/(4\log m)\le\varepsilon^3p_W/4$, i.e. $\log C_{A,\varepsilon}\gtrsim A\,\varepsilon^{-3}/p_W$. Case 3 adds $R=\lfloor A^2/\varepsilon^4\rfloor$, $P=O_{A,\varepsilon}(1)$, $p\le m^{0.1}$, Lemma 7.10 |
| Implied constant in Prop 1.17 / 7.1 | (1.28), p. 12; (7.3), p. 33 | EP | $\ll C_{A,\varepsilon}^A\,\mathbf E\,\mathrm{Geom}(4)^A\,n^{-A}$; non-trivial only for $n\gtrsim C_{A,\varepsilon}$ |
| Implied constant in Prop 1.14 | (1.26), p. 11; §6 | EP | Combine the rows for §6 with Prop 1.17 at length $n-k-j-1\ge0.1n$ |

**Ineffective steps: none found.** The proof has no compactness-in-the-infinite, no limit argument, no Baker-type or
Siegel-type input (Remark 7.5, p. 41, says Baker's theorem is deliberately not used). The only "by continuity" step
(Lemma 2.2) is on a compact torus with an explicit function and can be made numerical. Every "sufficiently large" is a
finite, computable threshold.

**A slip (DERIVED, harmless).** In the proof of Lemma 5.3 (pp. 27-28) the per-tuple bound $2^{-a_{[1,m_0]}}a_{m_0}$ is
weakened to $2^{-a_{[1,m_0]}/2}$ and then summed over all $m_0$-tuples, giving $(\sum_{a\ge1}2^{-a/2})^{m_0}=2.414^{m_0}$,
which is not $O(1)$ since $m_0\to\infty$. Keeping $2^{-a_{[1,m_0]}}(1+a_{m_0})$ sums to $3$; the second case's term
$3^n2^{-a_{[1,m_0]}}$ sums to $3^n\,\mathbf P(\lvert\mathrm{Geom}(2)^{m_0}\rvert>\tfrac12\log_2x)\le x^{0.16-0.49}$. So
Lemma 5.3 holds with an explicit constant; only the write-up needs the fix.

## 3. The obstruction: the bound at $B=2^{71}$ is vacuous

$\log 2^{71}=49.21$. For the bound $C(\log B)^{-c}$ to be below 1 one needs $C<49.21^{c}$: $C<2.18$ if $c=0.2$,
$C<7.02$ if $c=0.5$, $C<49.2$ even if $c=1$.

**(a) Bookkeeping lower bound, proof as written (DERIVED).** $c=0.2$, and the window term alone gives
$C_{20}\ge575$, so $C_{3.1}\ge575\times5005\approx2.9\times10^{6}$ and
$C_{3.1}\,(\log2^{71})^{-0.2}\ge1.3\times10^{6}$. This is a lower bound on what the proof can deliver, not an upper
bound on the true share. Vacuous by six orders of magnitude.

**(b) Threshold argument (DERIVED).** Theorem 3.1's proof sums the error of (1.20) over every scale between about
$N_0^{1/\alpha^2}$ and $x$. If the proof's error at even one of those scales is trivial (at least 1), the summed bound
exceeds 1. Let $x_*$ be the least scale at which Section 5 gives a non-trivial (1.20). Then the method says nothing for
any $N_0$ with $\log N_0<\log x_*/\alpha^2$: there is no way to start the telescoping above $N_0$, because its base step
is exactly "starts below the scale already satisfy $\mathrm{Syr}_{\min}\le N_0$". With Tao's parameters,
$\log x_*\ge10^5$ (so that $m_0\ge1$) and $\log x_*>6.3\times10^{13}$ (so that the window $I_y$ is non-empty).
Against $\log 2^{71}=49.2$, the method is silent at this cutoff, however carefully the constants are tracked. At
$x=2^{71}$ itself: $m_0=0$, $n_0=7$ Syracuse steps, (1.19)'s error is $0.98$ and the window error is $264$.

**(c) The Fourier step makes the threshold far larger (ESTIMATE).** Lemma 7.4's separation must exceed the overshoot
distance $D$ used in (7.50); with $D=3$ ($p_W\approx0.19$) this needs $\varepsilon\le e^{-30}\approx10^{-13}$. Case 2 of
Prop 7.8 then needs $\log m\gtrsim A\varepsilon^{-3}/p_W\approx10^{40}A$, so Prop 1.17 is non-trivial only for
$n\gtrsim\exp(10^{40})$ (about $\exp(10^{26})$ with the $e^{-c\varepsilon^2}$ gain). Through §6 and $m_0=10^{-5}\log x$,
that puts $\log x_*$ beyond $10^6\exp(10^{26})$: $x_*$ is a triple exponential.

**(d) Retuning does not rescue $2^{71}$ (ESTIMATE).** The architecture needs, at each scale, a first-passage window
$(\alpha-1)\log x$ much wider than the $\sqrt{\log x}$ fluctuation of the passage time, with $\alpha-1\lesssim0.04$ (only
about $\tfrac12\log_2 y$ Syracuse steps are controlled by uniform low bits). That alone needs $\log x\gg625$, versus 49.
With $c\le1/2$ and $\alpha\le1.04$ the telescoping factor is at least 51, so $C_{20}$ would need to be below $0.13$ even
if every scale were valid.

**Verdict.** Every constant is effective, but the explicit bound at $B=2^{71}$ is vacuous: the true output of this proof
there is "share $\le$ something $>1$". The route is dead for any cutoff reachable by computation, which matches the
referee's prior. A meaningful bound needs either (i) verification up to a $B$ with $\log B$ above the proof's threshold
(impossible: at least $e^{10^5}$ even before §7), or (ii) a different argument that controls first passage at small
scales.

## Open steps

1. OPEN, low value: write out $C_{A,\varepsilon}$ for Prop 1.17 fully (Case 3 of Prop 7.8, Lemma 7.10, the choice of $P$).
   It is explicit in principle but only moves an already astronomical threshold.
2. OPEN, cheap: a rigorous numeric Lemma 2.2 for Geom(2), Pascal and Hold (interval arithmetic on the closed-form mgfs).
   Reusable elsewhere (W03's short-path lemma, E03).
3. OPEN, cheap: write the corrected proof of Lemma 5.3 (above) and, if confirmed by a second reader, tell the author.
4. OPEN, research: Tao's suggested exponential decay $O(e^{-cn})$ in (1.28) with an explicit $c$ would remove the
   $\varepsilon$-induction (c) but not obstruction (b)/(d).
5. OPEN, research: replace Section 5 at small scales by exact computation of first-passage laws
   (the referee's next step 3 measures this). Only a method valid near $\log x\approx50$ could give a non-vacuous number
   at $2^{71}$; nothing in this paper does.

## Appendix: arithmetic (python3)

| Quantity | Value |
|---|---|
| $\log 2^{71}$ | 49.2134 |
| $49.2134^{-c}$ for $c=0.1,0.2,0.5,1$ | 0.677, 0.459, 0.143, 0.0203 |
| $\alpha^{2c}/(1-\alpha^{-c})$, $\alpha=1.001$, $c=0.2/0.5$ | 5005 / 2004 |
| Window constant $2\log(4/3)/((\alpha-1)\alpha)$ | 574.8 |
| $\log x$ needed for $I_y\ne\emptyset$ | $6.27\times10^{13}$ |
| $\log x$ needed for $m_0\ge1$ | $10^5$ |
| $I(1.9)$ for Geom(2), (1.19) exponent $I/(10\log2)$ | 0.002633, 0.00038 |
| Prop 1.9 rate, $n'=3n$ | 0.245 bits per step |
| $\sum_{a\ge1}2^{-a/2}$ | 2.4142 |
| Hold: $\mathbf E$ of $l$-part; overshoot $\le3,10,15$ | 16.000; 0.188, 0.478, 0.621 |
| $\varepsilon\le e^{-10D}$ for $D=3$; $\varepsilon^{-3}$ | $9.4\times10^{-14}$; $1.2\times10^{39}$ |
