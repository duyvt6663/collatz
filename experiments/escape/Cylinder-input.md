# Finite counting inputs for the row with competing dates

This companion to [the row with competing dates](Filtered-row.md) supplies the positive-prefix count of
[N169](https://research-crafter.com/p/collatz/map?step=N169) and the finite
construction of [N2787 §§2–3](https://research-crafter.com/p/collatz/map?step=N2787).
Credit for the latter argument goes to N2787, building on
[N151](https://research-crafter.com/p/collatz/map?step=N151),
[W480](https://research-crafter.com/p/collatz/docs/W480) and
[N637](https://research-crafter.com/p/collatz/map?step=N637).
We include the estimates for the critical words and their overlaps below.
The only asymptotic counting formula used without proof is Stirling's formula.

Use the shortcut $T(x)=x/2$ on positive evens and $(3x+1)/2$ on odds.
A word is a list of input parities. It reaches $y$ if some positive start
follows that list to $y$. With $a$ odd inputs in $t$ steps it is fast if $3^a/2^t>1$.
Set $\alpha=\log_2 3$, $q=1/\alpha$, $\beta=H_2(q)$ for binary entropy,
$\delta=1-\beta$, and $F(t)=2^{-\delta t}(1+t)^{-3/2}$.

1. At length $t$ there are $O(2^t F(t))$ words with every nonempty prefix fast.
2. For every sufficiently large $n$, some disjoint residue classes modulo a
   common power of three of order $2^n$ occupy a fraction $\gg F(n)$ of all
   residues. At every positive integer in those classes the shortest fast
   word reaching it has length in $[n,n+C_0]$, for an absolute $C_0$.

## 1. A path count with a fixed endpoint

Take auxiliary independent bits with probability $q$ of one. Let $S_j$ be
the number of ones through step $j$ minus $qj$. For $A\ge0$ and $v\ge-A$,

$$
\Pr(\min_{0\le j\le t} S_j\ge-A,\ S_t=v)
\ll (1+A)(1+A+v)(1+t)^{-3/2}. \tag{1}
$$

For either sign of the walk the probability of staying above $-A$ through
$m\ge1$ steps is $O((1+A)/\sqrt m)$. Stop at time $\sigma$ upon exiting
$[-A,\sqrt m]$ or at $m$, whichever comes first. The stopped value $W$ has
mean zero and $\mathbb E W^2=q(1-q)\mathbb E\sigma$ by conditioning each
increment on its past. Since $(W+A+1)(\sqrt m+1-W)\ge0$, the second moment
is at most $(A+1)(\sqrt m+1)$. Thus $\Pr(\sigma=m)\ll(1+A)/\sqrt m$.
An upper exit costs at most $(A+1)/\sqrt m$ by the mean and the lower bound
on $W$. These two events cover survival.

Apply this to the first $\lfloor t/3\rfloor$ steps and independently to the
last $\lfloor t/3\rfloor$ steps read backwards with sign reversed, since
$S_{t-i}-S_t\ge-A-v$. After fixing these parts, the middle steps must hit
one prescribed total. Their largest binomial point probability is
$O(t^{-1/2})$ by Stirling, giving (1) after covering small $t$ separately.
A word ending at $v$ has probability $2^{-\beta t+\tau v}$ with
$\tau=\log_2(q/(1-q))>0$. Apply (1) with $A=0$ and sum the counts over
$v\ge0$ spaced by one. The series with terms $(1+v)2^{-\tau v}$ is
uniformly bounded. This proves the first assertion.

## 2. Critical words with controlled multiplicity

A forward gap of length $g\ge1$ consists of one odd step followed by $g-1$
even steps. Read backwards from $y$, it gives $(2^g y-1)/3$ whenever
$2^g y\equiv1\bmod3$. This is positive and odd. Each list of $m$ gaps is
legal on precisely one class modulo $3^m$. Indeed each additional inverse
gap fixes one more digit, since changing the endpoint by $3^j$ after $j$
digits are fixed changes the inverse state by a power of two.

In forward order write $D_j=g_1+\cdots+g_j-\alpha j$, $D_0=0$.
Put $r=-\log_2(1-q)>1$ and $L_m=2^{\alpha\beta m}(1+m)^{-3/2}$.
For $B\ge0$, $e\le B$ we have

$$
\#\{\text{lists of }m\text{ gaps}:\max D_j\le B,\ D_m=e\}
\ll L_m(1+B)(1+B-e)2^{re}. \tag{2}
$$

To count the lists, encode each gap as $g-1$ zeros followed by a one,
so the $j$-th one occurs at $\alpha j+D_j$. With $t=\alpha m+e$ the
encoded walk satisfies $S_s\ge-1-qB$ throughout and $S_t=-qe$.
Indeed before the next one, if $j$ ones have appeared then $s\le\alpha(j+1)+B$.
Apply (1), use $t\ge m$ and divide by the probability of a single string,
$q^m(1-q)^{t-m}=2^{-\alpha\beta m-re}$. The empty list also satisfies (2).

For $m\ge1$ fix $t=\lceil\alpha m\rceil$ and $E=t-\alpha m\in[0,1)$.
At least $m^{-1}\binom{t-1}{m-1}\gg L_m$ lists have $\max D_j\le1$.
Indeed rotate any composition of $t$ into $m$ positive parts just after a
maximum of $D_0,\dots,D_{m-1}$. Each new partial sum is at most $E$,
with at most $m$ originals for any rotated list. The estimate follows by
Stirling since $t=\alpha m+O(1)$.

The inverse start at a legal endpoint $y$ is

$$
2^E y-Z,\qquad Z=\tfrac13\sum_{j=0}^{m-1}2^{D_j},
$$

by composing the inverse gaps. Over the preceding lists the sum of $Z$
is $O(L_m)$. To see this, split at $j$ with $D_j=e\le1$. In (2) use
ceiling $1$ and endpoint $e$ on the first part, then ceiling $1-e$ and
endpoint $E-e$ on the second. With the factor $2^e$, the bound is
$O(2^e(2-e)^2L_jL_{m-j})$. Sum over $e\le1$ spaced by one, then use
$\sum_{j=0}^m L_jL_{m-j}\ll L_m$ by splitting at $m/2$.

Thus $\gg L_m$ lists have $Z\le A_0$ for a sufficiently large absolute
$A_0$. At one positive lift of a fixed residue, their starts are distinct
integers in an interval of length $A_0$, since the start fixes its path.
Keep one list per residue. We retain $\gg L_m$ different residues.

**Overlap bound.** For any prescribed low $i$ ternary digits, at most
$O(L_{m-i})$ retained residues have those digits, uniformly for $0\le i\le m$.
Split at $j=m-i$ with $D_j=e$. The first part has
$O(L_j(2-e)2^{re})$ choices by (2). The last $i$ gaps have fixed total
and fixed endpoint residue modulo $3^i$. Their own offset is at most
$A_0 2^{-e}$ by the formula for $Z$. At a common positive lift this leaves
at most $1+A_0 2^{-e}$ choices. Summing over $e\le1$ gives the claim since
$r>1$.

## 3. Forcing the first fast word to occur late

In inverse order a gap is a sequence of doublings followed by one odd
inversion. A first fast inverse prefix can occur only at such an inversion,
since a doubling divides the forward multiplier by two. This also handles
words with extra initial forward even steps.

Fix the low $d$ digits of the target to be those of $1$. Every inverse
list with at most $d$ gaps is then legal exactly as at $1$, and no such
nonempty list is fast. Indeed a legal list of $d$ gaps of total length $l$
has a positive integer start strictly below $2^M$ at $1$, where
$M=l-\alpha d$. In particular $M>0$, and at fixed $l$ there are at most
$2^M$ legal lists. The same argument works for fewer gaps.

The smallest possible $M$ tends to infinity with $d$. Otherwise a fixed
bounded start would reach $1$ along arbitrarily long paths with odd
fraction tending to $q$. Once it reaches $1$ the orbit alternates $1,2$,
so that fraction tends to $1/2$. Consequently

$$
\sum_{\text{legal lists at }1\text{ of }d\text{ gaps}}
  (1+M)2^{-rM}=o_{d\to\infty}(1), \tag{3}
$$

by summing $(1+M)2^{-(r-1)M}$ over the possible lengths.

Take $m=\lceil n/\alpha\rceil$. At $y=1+3^d u$ the particular inverse
list of $d$ gaps of length two leads to $1+4^d u$. This permutes the next
$m$ digits as $u$ varies modulo $3^m$, so each retained residue of §2
gives one candidate class for $y$ modulo $3^{d+m}$.

Discard any candidate with a rival first fast inverse prefix at gap
$d+i$, $1\le i\le m$. Fix the rival's initial $d$ inverse gaps and $M$.
For its next $i$ gaps the total minus $\alpha i$ lies in
$[-M-(\alpha-1),-M)$, since one gap can reduce the excess by at most
$\alpha-1$. Every proper inverse partial excess of this part was at
least $-M$. Hence in forward order every nonempty partial excess is
negative, by subtracting a proper inverse partial excess from the total.
By (2) with ceiling zero there are $O(L_i(1+M)2^{-rM})$ choices.
Each fixes $y$ through $d+i$ digits, so it fixes the candidate continuation
through $i$ digits and removes at most $O(L_{m-i})$ candidates by the
overlap bound. By convolution and (3), the total loss is $o_{d\to\infty}(1)L_m$
uniformly in $m$. Choose $d$ sufficiently large once and retain $\gg L_m$
classes.

Each has a witness with $d+m$ gaps of total length $2d+\lceil\alpha m\rceil$.
Extend backwards by a fixed $k$ consecutive odd inversions, choosing one
lift through $k$ more digits. Take $(\alpha-1)k>(2-\alpha)d+1$.
The extended witness is fast and has length at most $n+C_0$ with
$C_0=2d+k+2$. Any fast word must pass through the first $d+m$ inverse
gaps without becoming fast, so these gaps alone take at least
$\alpha(d+m)\ge n$ steps. All these conditions hold for every positive
lift. The final modulus $3^{d+m+k}$ is of order $2^n$ and the occupied
fraction is $\gg L_m3^{-d-m-k}\asymp F(n)$. This proves the second
assertion.
