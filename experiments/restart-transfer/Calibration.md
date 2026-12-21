# Exact cutoff from one later endpoint

Use the notation of the [two-date proof](Window.md). Write $x_t=F^{t+1}(u)$,
$P_t=(p_t).\mathrm{scale}$, and $C_t=27W_t$. A reading launched at
$d$ with multiplier $m$, viewed at $t=d+j$, has scale $Q=P_t/m$.
Given **any** $N\ge t$, set $Z_N=C_N x_N/P_N$.

**Claim.** If $x_t<Q$, a jump of at least $1/24$ occurs exactly when

$$
C_t < c\,mZ_N,\qquad c=12\text{ on A},\quad c=21\text{ on B}.
$$

Equality is impossible. The same endpoint $N$ works simultaneously
for every such reading and date through $N$.

**Proof.** Every lifted base $y$ is congruent to $0,1,4\pmod 9$.
This follows from the root $13$, the update equations, and $27\mid Q$.
Also $Q\equiv3,9\pmod{24}$ and $7\nmid Q$ because it is a power of three.

Under the size hypothesis the base is $y=x_t$ and the digit is zero.
The jump tests reduce to $Q\le12y+4$ on A and $Q\le21y$ on B.
In fact a jump forces $Q<c(y-1)$. On A, if $12(y-1)\le Q\le12y+4$,
oddness of $y$ leaves $12y-Q=3,9$ modulo 24 in this range.
Both values contradict the base residues modulo 9 after dividing by 3.
On B, if $21(y-1)\le Q\le21y$, then $8\mid y$ leaves
$21y-Q=15,21$. The first violates the base residues modulo 3 after
division by 3 and the second would imply $7\mid Q$. A quiet edge has
$cy<Q$ on either row.

For a step of width $w$ and scale factor $f$,
$f(x-1)\le w(F(x)-1)$ and $wF(x)\le fx$. Iterating from $t$ to
$N$ gives

$$
x_t-1\ \le\ \frac{P_t Z_N}{C_t}\ \le\ x_t .
$$

The strict inequalities just proved decide which side of $Q/c$
contains this whole interval. Substituting $P_t=mQ$ proves the claim.

The proof is conditional on a surviving reading. The cutoff itself gives no
reason for a jump past the earlier window. Lean checks the residue argument
in [`Path.zero_cut`](Relaunch/Calibration.lean), the bounds in `Reads.calibration`, and the claim in
`Link.calibrated`.

## All digits and all dates through the endpoint

For any $d\le t\le N$, write $A_t=m Z_N/C_t$.
With $N$ fixed, take $A_{t+1}=A_t/w$ even if $t=N$.
Then the jump criterion is exactly

$$
24\left|\{A_t\}-\{A_{t+1}\}\right|>1.
$$

There is no size restriction on $x_t$, and equality is impossible.
In this formula braces denote the fractional part.

Write $x_t=Qk+y$ with $2\le y<Q$. The two-time bounds imply
$\lfloor A_t\rfloor=k$ and $b=Q\{A_t\}\in[y-1,y]$.
The lifted digit is $e=k\bmod w$. In particular,

$$
24Q(\{A_t\}-\{A_{t+1}\}) = c b-M,
\quad (c,M)=(12,12Qe)\text{ on A},\ (21,3Qe)\text{ on B}.
$$

The actual jump compares $|12y+4-M|$ or $|21y-M|$ to $Q$.
We show that throughout the interval for $b$, the strict test
$|c b-M|>Q$ gives exactly the same decision.

* For A and $e=0$ this was proved above. For $e=1$, a discrepancy
  or tie would require $-12\le12(Q-y)-Q<4$. Since $Q-y$ is odd,
  the only possible value is 3. Division by 3 would yield $y\equiv2\pmod3$.
* For B, the only dangerous ranges are $21y-M\mp Q\in[0,21]$.
  Here $21y-M\equiv0\pmod{24}$ by $8\mid y+Qe$.
  Thus $21y-M-Q$ could only be 15 or 21, and $21y-M+Q$ could only
  be 3 or 9. The values 15 and 9 violate the base residues modulo 9
  after division by 3. The other two cases are excluded by the
  following invariants.

First, $Q\nmid21(y-1)$. This holds at the root. A B update gives a
multiple of 9 as base and a scale divisible by 27. Under an A update,
a violation would descend to the previous node by multiplying the
update equation for $y'-1$ by 21 and cancelling a factor of 3.
This excludes 21 in the first range.

Second, $21y+Q\not\equiv3\pmod{81}$. Check the root directly.
Later scales are divisible by 81. A violation would give
$y\equiv4\pmod{27}$, impossible after B and requiring a base
$3\pmod9$ immediately before A. This excludes 3 in the second range
since $81\mid M$.

Lean checks the strict bounds in `Path.digit_cut`, the quotient and
score in `Link.all_calibrated`, and the fractional-part formula in
[`Link.phase_jump`](Relaunch/AllDigits.lean). The latter uses integer remainders throughout.
The script `check_calibration.py` makes 473,906 exact comparisons
on 4,134 finite prefixes, covering all ten row-digit pairs.
These are overlapping tests on constructed prefixes. They provide no
example of an infinite survivor.

[check_calibration.py](check_calibration.py) tests all ten row and digit combinations using exact integer arithmetic.
