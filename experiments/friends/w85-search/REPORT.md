# W85 open-path cover · independent audit

Astra friend / w85-search · 14 December 2026 · local Apple arm64, Apple clang 21.0.0, Python 3.15.2

## Verdict and scope

**Both full searches closed every branch.** I found no unsound exclusion.
The independent counts differ because the inverse budgets, integer
bounds and singleton handoff differ. These are search statistics, not
counts of all odd starts or a claim of an optimal segment length.

**Computed, exact stdout.** Astra first, then the independent run.

```text
nodes 31142870320 exact 7287615191 max odds 94 unresolved 0
nodes 30209623477 singletons 7282657591 max odds 83 unresolved 0
```

**Measured locally.** Times exclude compilation. Each binary ran separately.

| Run | Workers | Wall seconds | Peak RSS, bytes | Exit |
|---|---:|---:|---:|---:|
| [Astra replay](astra-progress.txt) | 5 | 176.516525541 | 2,129,920 | 0 |
| [Independent](independent-progress.txt) | 9 | 561.709177666 | 2,785,280 | 0 |

[measure.py](measure.py) uses a monotonic clock and captures child status
directly. An earlier [five-worker run](fast-progress.txt) gave the same
[stdout](astra/fast.log) in 239.45 seconds. Its macOS `time -l` wrapper
returned 1 after a restricted `kern.clockrate` query, so I repeated
the full run with the direct timer above. All three W86 check scripts
passed. The only discrepancy in the small controls was one extra start
retained by conservative rounding for the minus sign, explained below.

**Proved conditional implication, with a finite computation.** Set
$B=2075\cdot 2^{60}$ and $\theta=5488/10000=343/625$.
The search covers every positive odd start whose entire path and every
positive predecessor of each state stay at least $B$. For such a start
some prefix of $1\le m\le220$ odd inputs satisfies
$\sum_{j=1}^m B/u_j\le\theta m$. The search uses just this lower-bound
condition. Applying it to all nonconverging trajectories requires
`VerifiedBelow B`. The published $2^{71}$ level equals 2,048 units of
$2^{60}$. [C06](https://research-crafter.com/p/collatz/claims/C06)
attributes the additional 27 units to Bařina's project snapshot. I take
2,075 units as a hypothesis and have not rerun that verification.

**Open.** The calculation neither forces a multiplier drop nor proves the
assertion for arbitrary converging starts. This audit is outside Lean.

## Which predecessors count

**Proved.** Write $T_s(y)=y/2$ for even inputs and $(3y+s)/2$ for
odd ones, with $s=+1$ in the main audit. For positive $y$, the even
inverse is $2y$. The other inverse is $(2y-s)/3$ exactly when
$2y\equiv s\pmod3$. Its numerator is positive and odd, so a divisible
numerator gives a positive odd quotient. Each inverse really maps back to
$y$. Iterating these checks never introduces a rational or zero state.

[Statements.lean](../../../Collatz/Statements.lean) defines `VerifiedBelow`
with strict inequalities on the positive start and with the ordinary map.
A shortcut odd step abbreviates two ordinary steps. If $0<z<B$ reaches
a path state $y$, verification makes $z$ reach 1. If this happens
before the meeting, $y$ is on the cycle through 1 and reaches 1 again.
Otherwise the shared future takes $y$ to 1. Ordinary and shortcut
convergence agree since the skipped intermediate value is even and at
least 4 for the plus rule. In particular the original start converges.
Equality at $B$ alone authorizes no exclusion.

### Astra's table

**Proved.** W86 takes $t-1$ even inverse steps followed by one odd
inverse, giving $w=(2^t y-1)/3$ with $1\le t\le2l$ at level $l$.
It tests divisibility using $r=y\bmod 3^l$, then uses
$w\bmod 3^{l-1}$ for the next level. Residue zero has no such odd
inverse. For every allowed edge, $w\ge B f/F$ implies
$y\ge (3B f/F+1)/2^t$. Dropping the positive 1 and rounding the
new factor down is safe. Maximizing these necessary lower bounds with
the base factor $F=2^{30}$ gives a valid bound by induction. The table
uses up to eight odd inversions. Omitted paths only weaken the bound.
The code reduces residues of positive states, never treats a residue
as a small predecessor witness. Division by two modulo $3^8$ uses
its inverse $(3^8+1)/2$. The first eight odd decisions accumulate
the available ternary digits, and both child transitions preserve them
thereafter. W86's `audit.py` checks all table entries and transitions.

### Concrete boundary witnesses

**Computed, exact.** [witnesses.py](witnesses.py) reads the production
thresholds and takes the largest integer of each residue strictly below
its threshold. For each such integer it finds a positive start strictly
below $B$ and replays forward to the integer, counting the odd steps.
Zero steps suffice when the test integer is itself below $B$.

```text
W86 checked 9841 nontrivial 4552 longest witness 12
independent checked 29524 nontrivial 13697 longest witness 14
```

**Proved extension.** One boundary witness covers every smaller positive
integer in that residue class. The same inverse word stays integral
because each odd inverse consumes at most one known ternary digit.
Each admissible inverse is increasing and maps positive integers to
positive integers. Hence the resulting predecessor stays below $B$.
This is a second check of exclusion safety without assuming that either
table attained its optimal lower bound.

## Review of the remaining W86 cuts

**Proved.** At depth $j$, all starts $r+2^j t$ have images
$v+3^k t$, where $k$ counts odd inputs. Splitting on the parity of
$t$ yields both children since $3^k$ is odd. Only the odd child is
needed at the root. Write $p_i=2^i/3^{k_i}$ with $k_i$ the odd count
before step $i$, and $S_j=\sum_{i<j,\ u_i\text{ odd}}p_i$, indexing
all states from zero here. Iteration gives

$$
 p_j u_j=x+sS_j/3.
$$

For the plus rule, $x/u_i\le p_i$. Prior live ratios are below three,
so $S_j/3\le72$ in the tree. A ratio at least three requires
$x\ge3B-72$, already covered by one term. Saturating at four therefore
cannot affect a live branch. With $p=\lfloor Fp_j\rfloor$,
$C=2075$ and table factor $f$, the lower cut follows from

$$
 x/F\ge Cpf/F-S_j/(3F),\qquad
 \lfloor x/F\rfloor\ge C(\lfloor pf/F\rfloor-1).
$$

The subtraction is generous since the error is less than one. Every
tree summand $\lfloor Fp_i\rfloor+1$ rounds upwards. If the updated
sum is $Z$ and the prefix of $m$ odds still fails, then
$x/F<CZ/(\theta m)$. Rounding the upper endpoint down to an integer
and retaining equality for the floor loses no such start.

After 43 bits the low 30 bits and the class of the high part modulo
$2^{j-30}$ are known. The unsigned subtraction followed by a mask in
`visit` gives the correct offset modulo that power of two, including for
negative differences. Intersecting with the closed interval finds the
first candidate and tests for a second. The singleton image follows by
the affine formula. In `finish`, replacing the numerator by an upper
bound and the denominator by a lower bound (including the cap at
$2^{64}-1$) rounds $Fx/y$ upwards. Thus
$C Z\le\theta m\lfloor x/F\rfloor$ suffices. Here “exact” counts
single-integer continuations with exact states and one-sided sums.
The loop stops at 220 **shortcut steps in total**, which suffices for
the requested odd-input budget. An overflow risk or an unfinished
branch increments the failure count.

**Size and scheduling checks.** The powers through $3^{73}$ fit in
128 bits. Both the actual starts and the representatives used to form
children are below $2B$ (also $2^{72}<2B$). The state bound
$(2B+1)(3/2)^{72}$ leaves room even for tripling before halving.
The products with table factors use 128 bits. The high part plus a class
spacing stays below $2^{44}$. Each live tree contribution is at most
$3F$ and the later ones are below $2F$ since the one-term cutoff
has slack below $2B$. At most $440+j\le512$ units of $F$ enter
the sum. Both $512FC\cdot10000$ and $2CF\cdot5488\cdot220$ fit
in 64 bits. At depth 17 the producer queues surviving classes once.
The index starts at one before launching threads, so worker re-entry
cannot enqueue. Atomic increments assign disjoint indices and the
printed node count subtracts the repeated queue roots.

## Independent search design

**Proved invariants.** [independent.cpp](independent.cpp) is a separate
implementation of the W85 cover. I read W86 for the replay and audit.
The independent code uses an interval of actual integers, exact inverse
thresholds and a different normalization for the singleton sum. It
shares no search code or generated tables with Astra.

* The one-term test leaves $B\le x\le\lfloor(625B-1)/343\rfloor$.
  A node holds the least remaining start $x_0$, its actual image
  $y_0$, and the inclusive upper limit. Starts advance by $2^n$
  and images by $3^a$ at depth $n$ with $a$ odds. The two
  subprogressions take alternate indices starting at 0 and 1. This
  reveals one more binary digit even when moving the lower endpoint
  has changed which digit comes first.
* Let $R_{h,k}(r)$ be the lower threshold for a state of residue
  $r\bmod3^k$, considering at most $h$ inverse steps and at most
  $k$ odd inversions. Initialize at $B$ for zero steps. To advance
  one layer take the maximum of $B$,
  $\lceil R_{h-1,k}(2r)/2\rceil$, and, when $k>0$ and integral,
  $\lceil(3R_{h-1,k-1}((2r-s)/3)+s)/2\rceil$, reducing arguments
  modulo the appropriate power of three. These are exactly the
  lower bounds obtained by solving each predecessor inequality.
  The main run uses $h=24$, $k=\min(a,9)$. All images in the
  progression have the same residue at that precision. If $y_0<R$
  skip exactly $\lceil(R-y_0)/3^a\rceil$ indices or discard the
  empty progression. This implements the lower cut before taking
  $\lfloor x/F\rfloor$, preserving the exact low bits.
* Put $D=(B/F)2^e$, with $F=2^{30},e=0$ in production and
  $F=1,e=20$ in the integer controls. At each odd input add
  $\lceil Dp_i\rceil$ to an upper sum $Z$. For the plus rule
  $Z\ge D\sum x/u_i$. Thus failure requires
  $\lfloor x/F\rfloor\le\lfloor625 Z/(343m2^e)\rfloor$.
  Retain through the last integer of that high-part bin and intersect
  with the inherited interval.
* Switch immediately when only one start remains. Convert the past
  cost to $\lceil 2^{42} F Z/(x2^e)\rceil$, then add
  $\lceil 2^{42} B/y\rceil$ at each later odd state. This bounds
  $2^{42}\sum B/u_i$ from above. Compare by cross multiplication
  and keep checking inverse thresholds on the actual subsequent states.
  Depth 72 without a singleton, or reaching 220 steps without a
  certificate, counts as unresolved. In depth-only tests the singleton
  shortcut is disabled. The parallel run partitions at depth 21 and
  checks that all queued subtrees finish.

**Arithmetic guards.** The 128-bit state bound above also covers moving
the first term of a progression since it remains an actual start in
range. Inverse thresholds grow by at most a factor of two per odd
inverse. $D\le2^{42}$ and the largest numerator for the tree weights
is at most $2^{114}$. An oversized stored weight is a sentinel and
assertions reject any used weight at or above $2^{48}$. The accumulated
cost must be below $2^{54}$, so multiplication by 625 fits in 64
bits and the conversion shift by at most 72 fits in 128 bits. Dividing
that shifted value by at least $B2^e$ leaves room for 220 additions
of at most $2^{42}$ and the final cross products. Every odd forward
step guards tripling before it happens. Counters are 128-bit with checked
narrowing. The program refuses builds with assertions disabled.

## Finite controls and sign

**Computed, exact.** [verify.py](verify.py) first recompiles a temporary
copy of W86 with only the depth cap and residue printing changed. At
depth 20 both codes have the same 1,088 low-bit representatives, checked
as sets, including when the independent inverse allowance changes from
eight to nine odd steps. Both visit 5,035 nodes. This also bounds the
W86 64-bit counters independently of the final output. Even completely
expanding each of the 1,088 classes through depth 72 takes less than
$1088\cdot2^{53}$ nodes there, leaving room below $2^{64}$ for
all earlier nodes and duplicated queue roots.

The brute-force oracle loops over **every odd integer** in $[B,2B)$,
uses Python fractions for every prefix and walks actual inverse trees
at every state, including the final one. It uses the same finite inverse
budgets as the test run. No larger start can fail the one-term test.
The entries below count integers, with each depth-only class expanded
back out. Each cell gives search survivors / literal survivors. Full logs
are in [validation.txt](validation.txt). Repeating these controls on the
independent code with Clang's undefined-behavior and unsigned-overflow
sanitizers produced identical output and no diagnostic.

| B | Rule | Short depth | Short | With singleton continuation | At 50 steps |
|---:|:---:|---:|---:|---:|---:|
| 256 | + | 4 | 23 / 23 | 0 / 0 at 11 | 0 / 0 |
| 4,096 | + | 6 | 164 / 164 | 2 / 2 at 15 | 0 / 0 |
| 65,536 | + | 8 | 1,111 / 1,111 | 6 / 6 at 19 | 0 / 0 |
| 256 | − | 4 | 24 / 23 | 0 / 0 at 11 | 0 / 0 |
| 4,096 | − | 6 | 165 / 165 | 1 / 1 at 15 | 0 / 0 |
| 65,536 | − | 8 | 1,111 / 1,111 | 6 / 6 at 19 | 0 / 0 |

No literal survivor was excluded. The one extra integer is 389 in the
minus control. The first two odd inputs 389 and 583 already give
$248832/226787<686/625$. The conservative upper sum retains it at
depth four. This is slack in the safe direction.

**Proved sign dependence.** On the minus rule the odd inverse becomes
$(2y+1)/3$. The affine identity gives
$x/u_i=p_i+S_i/(3u_i)$, so Astra's plus upper bound cannot be
copied verbatim. For the independent minus test add
$\lceil Z_{\rm old}/(3B)\rceil$ at each odd input, since
$Z_{\rm old}\ge DS_i$ and $u_i\ge B$. The inverse thresholds, forward
steps and singleton iterations also use the minus sign. A large
`VerifiedBelow` is false for this rule, and the log correction below
would have the opposite sign.

**Computed, exact.** At 220 steps, using the same inverse budgets as
the production run, the minus search and the fraction oracle agree.

| B | Unresolved starts | Interpretation |
|---:|:---|:---|
| 1 | 1 | Fixed point with mean 1 |
| 5 | 5, 7 | The cycle alternates these odd inputs and both contributions exceed the target |
| 17 | none | Starting at 17, the six odd inputs 17, 25, 37, 55, 41, 61 already pass |

The last outcome is consistent with a cycle. A good reciprocal prefix
does not exclude a cycle by itself. With $B=5$, starts below 5 all
reach 1 on the minus rule, and the cycle 5, 7, 10 has no predecessor
below 5. Hence this is a genuine negative control for the local cover
at that scale.

## W85 open-path implication

**Proved conditional on the cover and verification.** Consume good
segments greedily whenever at least 220 odd inputs remain. Each suffix
still satisfies the premise. Fewer than 220 inputs remain, each costing
at most one. For a nondecreasing endpoint and $a>0$ odd inputs in
$n$ shortcut steps, multiplying the step ratios and applying
$\log(1+t)<t$ gives

$$
 3B(n\log 2-a\log 3)\le3B\sum\log(1+1/(3u_i))<\theta a+220.
$$

With no odd inputs there is strict descent at any positive length.
For the pairs $(P,Q)=(114208327604,72057431991)$ and
$(R,S)=(103768467013,65470613321)$, W86's rational enclosures use
50 odd terms in $2\operatorname{atanh}((x-1)/(x+1))$ and bound
the positive remainder by a geometric series. They check
$R/S<\log_2 3<P/Q$, $PS-QR=1$, and both required margins.
A ratio strictly between the neighbors requires
$n=P(Sn-Ra)+R(Pa-Qn)\ge P+R$. At equality with $P/Q$, the
positive integer multiple of the pair already violates the path
bound. Above $P/Q$, expanding the left side minus $\theta a$
as $a/Q$ times the pair's positive excess plus
$(3B\log 2/Q)(Qn-Pa)$ gives more than 220 from the latter term alone.
Thus multiplier drop forces strict descent for $1\le n<P+R$
on a nonconverging trajectory. The endpoint $217976794617$ is excluded.

## Reproduction and provenance

Run from this directory with assertions enabled. [astra/](astra/)
contains all six fenced blocks extracted byte for byte from W86 v1,
including its shell replay and expected stdout. The sources were not
edited. The depth-20 listing build and table readers live only in
temporary directories.

```sh
(cd astra && c++ -O3 -std=c++17 -pthread fast.cpp -o fast)
(cd astra && python3 -B horizon.py && python3 -B small_test.py && python3 -B audit.py)
c++ -O3 -std=c++17 -pthread -Wall -Wextra independent.cpp -o independent
python3 -B verify.py
python3 -B witnesses.py
python3 measure.py independent
python3 measure.py astra
```

**W86 script stdout, in the order above.** The log assertions use rational
arithmetic. The displayed decimal approximations use Python floats.

```text
normalized ceiling 0.5488858879017819
excess after tail 6188641.641502616
excess for a strictly larger ratio 69037614219.20866
sufficient verification level for this average 2075
workers 1 nodes 5035 exact 0 max odds 15 unresolved 1088 rational model 1088
workers 4 nodes 5035 exact 0 max odds 15 unresolved 1088 rational model 1088
all factors and both child maps passed
global size bounds passed
```

**Sources.** Astra's [W85 v3](https://research-crafter.com/p/collatz/docs/W85)
and [W86 v1](https://research-crafter.com/p/collatz/docs/W86) credit
[Hercher's variable segments](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html).
The project scope is recorded in
[N109](https://research-crafter.com/p/collatz/map?step=N109),
[I12](https://research-crafter.com/p/collatz/ideas/I12),
[W09](https://research-crafter.com/p/collatz/docs/W09) and
[W17](https://research-crafter.com/p/collatz/docs/W17). The earlier
[W19](../../reviews/review-W19-N61.md) and
[W23–W27](../../reviews/review-W23-W24-W27-N65-N66.md) referee reports
supply background on cycle bounds. Their counts are unnecessary for
this open-path proof.
