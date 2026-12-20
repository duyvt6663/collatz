# Many retained targets at the exact binary scale

**Written argument for independent review.** This strengthens the lower count in [Filtered-row §2](Filtered-row.md) down to $Y=2^n$. In [N2795](https://research-crafter.com/p/collatz/map?step=N2795) the height cutoff $2^n$ is called the diagonal. The construction chooses a shortest path with a prescribed number of odd inputs, then fills the exact time budget with odd steps at the beginning. The same starts pass the ordinary comparison against every smaller positive start. A bound from [N2723](https://research-crafter.com/p/collatz/map?step=N2723) controls competition from longer paths.

## 1. Statement and inputs

Use $T(x)=x/2$ on positive evens and $(3x+1)/2$ on positive odds. Write $K_j(x)$ for the number of odd inputs through $j$ steps and put

$$
 P_j(x)=3^{K_j(x)}/2^j,\qquad f_j(y)=\max_{T^j x=y}P_j(x),
 \qquad h_j(y)=y/f_j(y).
$$

The maximum is finite since $x\le2^j y$, and $2^jy$ is a preimage. A path is fast if its multiplier exceeds one. A target $z$ is retained at date $n$ if $f_n(z)>f_s(z)$ for every $0\le s\le2n$ with $s\ne n$. Ties within a date are allowed. Let $\alpha=\log_2 3$, $\beta=H_2(1/\alpha)$ for binary entropy, $\delta=1-\beta$, and $F(n)=2^{-\delta n}(1+n)^{-3/2}$.

Call a start $u$ **clear through $n$** if its states at dates $0,\ldots,n$ are distinct and none coincides with any state at dates $0,\ldots,n$ from any positive start $v<u$.

For absolute constants $0<c<1<C$, uniformly for every sufficiently large integer $n$ and every real $Y\ge2^n$,

$$
 \boxed{\#\{z\le CY:z\text{ retained at }n,\ cY<h_n(z)\le Y\}\asymp YF(n).} \tag{1}
$$

The lower bound holds with all of the following extra requirements simultaneously, for some absolute $\gamma>0$ and $L=\lfloor2^{\gamma n}\rfloor$.

* The least maximizing start $u$ at date $n$ has $u>cY$ and is clear through $n$.
* In fact $T^i u\ne T^j v$ whenever $0<v<u$, $0\le i\le n$ and $0\le j\le L$.
* Also $f_n(z)>f_s(z)$ for all $0\le s\le L$, $s\ne n$.

Thus $\asymp YF(n)$ distinct starts through $Y$ are clear through $n$. The upper bound for this statement follows by (2) at $t=0$ and a cover by intervals of length $2^n$, since clarity forces strict ascent above the initial value. The stronger asymmetric comparison concerns the first $n$ dates of $u$. It does not require the full path of $u$ through $L$ to be clear.

The upper estimate for (1) holds even with no restriction on $z$. At $Y=2^n$, every target in (1) satisfies $z\le3^n$ since $f_n\le(3/2)^n$.

We use two prior counting arguments.

* [Cylinder-input §§1–3](Cylinder-input.md), following [N169](https://research-crafter.com/p/collatz/map?step=N169) and [N2787](https://research-crafter.com/p/collatz/map?step=N2787), supplies the positive-prefix count and a family of residues described in §2 below. We stop the construction in its §3 immediately **before** the final extension by odd inversions. Its critical-word estimates build on [W480](https://research-crafter.com/p/collatz/docs/W480), [N637](https://research-crafter.com/p/collatz/map?step=N637) and the guard at 1 in [N151](https://research-crafter.com/p/collatz/map?step=N151).
* The upper half of [N2723 (1)](https://research-crafter.com/p/collatz/map?step=N2723), with $\varepsilon=\delta/2$, supplies some $\rho>0$ such that, uniformly in intervals $I$ of $2^n$ consecutive positive integers and integers $0\le t\le\rho n$,

$$
 \#\{x\in I:T^j x>x\text{ for }1\le j\le n+t\}
 \ll 2^n F(n) 2^{-\delta t/2}. \tag{2}
$$

Only the upper bound is needed. It comes from [N2715 §1](https://research-crafter.com/p/collatz/map?step=N2715) and [N2710](https://research-crafter.com/p/collatz/map?step=N2710), which uses the Subspace Theorem. Consequently the constants and onset here are ineffective. Neither a lower bound for actual continuation nor a distributional assumption on an integer orbit is needed.

## 2. Beating every shorter path

A forward gap is one odd step followed by any number of even steps. A list of $r$ gaps is legal at a single ternary residue modulo $3^r$, and at every positive integer in that residue. Indeed reversing a gap of length $g$ sends $y$ to $(2^g y-1)/3$ when $2^g y\equiv1\bmod3$, fixing one more digit at each odd inversion.

By the indicated intermediate step of Cylinder-input §3, for some fixed integer $d$ and every sufficiently large $m$ there are

$$
 \gg 2^{\alpha\beta m}(1+m)^{-3/2}
$$

distinct residues modulo $3^{d+m}$ with the following two properties at every positive lift.

1. No fast path has at most $d+m$ odd inputs.
2. Some list of $d+m$ gaps has length $2d+\lceil\alpha m\rceil$.

The first property includes paths with extra initial forward even steps, since deleting these would only improve a fast path. The second comes from the $d$ inverse gaps of length two followed by the chosen $m$ critical gaps.

Choose a fixed integer $K$ with $(\alpha-1)K>(2-\alpha)d+\alpha$ and set

$$
 m=\left\lfloor\frac{n-2d-K}{\alpha}\right\rfloor,\qquad r=d+m.
$$

For each of the listed residues take a **shortest** legal $r$-gap list, breaking any tie once. Its length $\ell$ satisfies

$$
 \alpha r<\ell\le2d+\lceil\alpha m\rceil\le n-K,\qquad
 \ell-\alpha r<(2-\alpha)d+1.
$$

Prepend $n-\ell$ odd steps in forward order. The resulting parity word has length exactly $n$ and multiplier

$$
 M=(3/2)^{n-\ell}3^r/2^\ell>3/2.
$$

Indeed $\log_2 M=(\alpha-1)(n-\ell)-(\ell-\alpha r)>\alpha-1$. Also $n-\ell<n-\alpha r<(2-\alpha)d+K+\alpha$, so $M$ is bounded by an absolute constant $C_1$.

For **every** positive start realizing this word, its endpoint $y$ lies in the chosen residue. A rival of length $s<n$ with at most $r$ odd inputs has multiplier at most one. Otherwise its suffix starting at the $r$-th odd input from the end is a legal $r$-gap list. Its length $l$ therefore satisfies $l\ge\ell$. The rival's multiplier is bounded by

$$
 (3/2)^{s-l}3^r/2^l\le(3/2)^{n-1-\ell}3^r/2^\ell=(2/3)M.
$$

Thus every shorter path has multiplier at most $(2/3)M$. In particular every nonempty prefix is fast, since deleting a prefix of multiplier below one would give a better, shorter path. A nonempty prefix cannot have multiplier exactly one.

## 3. Realizing the words within the height cutoff

Each length-$n$ parity word fixes exactly one start modulo $2^n$. To see this, the two lifts modulo $2^{i+1}$ of a residue with prescribed first $i$ bits have states differing by $3^{K_i}$ after $i$ steps. The lifts have opposite next parities. Each chosen word therefore occurs at least $\lfloor Y/2^n\rfloor\ge Y/2^{n+1}$ times through $Y$. Distinct listed residues give distinct targets, and within each word the map to the target has positive slope. There are $\gg 2^{\beta n}(1+n)^{-3/2}$ listed residues since $\alpha m=n-O(1)$. This yields $\gg YF(n)$ distinct targets.

For a path from $x$ let $H_j(x)=T^jx/P_j(x)$. Each even step leaves this unchanged, and each odd input at date $j$ adds $1/(3P_j(x))$. Since $P_0=1$ and all positive prefixes of the chosen paths are fast,

$$
 x\le H_n(x)\le x+n/3.
$$

Discard the $O(n)$ starts above $Y-n/3$. This loses a negligible fraction uniformly in $Y\ge2^n$. We can also discard all starts at most $2^{-A}Y$ for a large fixed integer $A$. The positive-prefix count of Cylinder-input §1 gives $O(2^bF(b))$ words at length $b=n-A$, each realized at most $1+2^{-A}Y/2^b$ times through this smaller cutoff. We lose at most

$$
 O(2^{-A}YF(n-A))\ll 2^{-\beta A}YF(n)
$$

uniformly for $n\ge2A$. Choose $A$ large enough to keep at least $aYF(n)$ targets for some $a>0$. Each has a witness $x>2^{-A}Y$, $H_n(x)\le Y$, $y=M H_n(x)\le C_1Y$. The same positive-prefix count with $b=n$ gives the upper bound in (1), because every retained target through height $Y$ has a maximizing start through $Y$ with all nonempty prefixes fast.

## 4. Ruling out distant competitors

Fix $0<\gamma<\rho\delta/2$, let $L=\lfloor 2^{\gamma n}\rfloor$, and take an integer $B\ge1$ to be chosen below. Use $n$ large enough that $L\ge2n$. Discard every target reached at any time $n+B<j\le L+n+B$ by a start $v\le Y$ with $T^i v>v$ for every $1\le i\le j$. For fixed $j=n+t$, each candidate start yields only one target. Cover the starts through $Y$ by $O(Y/2^n)$ intervals as in (2). Apply (2), using monotonicity at $t=\lfloor\rho n\rfloor$ for larger $t$. Thus the number of targets discarded is at most

$$
 C_2 YF(n)\left(\sum_{t>B}2^{-\delta t/2}
            +(L+n+B)2^{-\delta\lfloor\rho n\rfloor/2}\right)
$$

with $C_2$ independent of $B$. Choose $B$ so that the first term in parentheses times $C_2$ is below $a/4$, then take $n$ sufficiently large for the second term. At least $(a/2)YF(n)$ targets remain.

## 5. Reconciling ordinary minima and maximum multipliers

For each remaining target $y$, compare all paths reaching it at dates $0,\ldots,L+n+B$. Let $u$ be the smallest positive start reaching it and $j$ its first such date. We have $u\le x$. No state repeats through $j$, by minimality of the time. All states after date zero through $j$ exceed $u$, by minimality of the start. The product formula and distinctness therefore give

$$
 H_j(u)
 =u\prod_{\substack{0\le i<j\\ T^i u\text{ odd}}}
      \left(1+\frac1{3T^iu}\right)
 \le u\prod_{i=0}^{j-1}\left(1+\frac1{u+i}\right)
 =u+j.
$$

The inequality follows by including every state, enlarging each factor, then sorting the distinct positive inputs. If $j<n$, §2 implies $H_j(u)\ge(3/2)H_n(x)\ge(3/2)x$, contradicting $H_j(u)\le x+n$ for large $n$ since $x>2^{-A}Y$. By §4 we also have $j\le n+B$.

Let $w$ maximize the multiplier to $y$ over the same range of dates, at duration $m$. Write $P_*=P_m(w)$ and $h_*=y/P_*$. Then $P_*\ge M$ and $w\le h_*\le H_n(x)\le Y$. The maximizing duration is unique by prime factorization. All nonempty prefixes are fast by deletion, which gives $T^i w>w$ for every $1\le i\le m$. Thus $n\le m\le n+B$ by §§2 and 4. Its last $n-1$ steps alone have multiplier at most $(2/3)M$ by §2, so

$$
 P_*\le(3/2)^{B+1}(2/3)M=(3/2)^B M,\qquad
 h_*\ge (2/3)^B H_n(x)>(2/3)^B 2^{-A}Y.
$$

Now $h_*\le H_j(u)\le u+j\le w+j\le h_*+n+B$. The ratio $H_j(u)/h_*=P_*/P_j(u)$ belongs to $\{3^a2^b:a,b\in\mathbb Z,\ |b|\le B\}$. This set has a fixed gap above one because only finitely many of its values lie between 1 and 2. But the ratio is at most $1+(n+B)/h_*=1+o(1)$ uniformly. Hence $H_j(u)=h_*$ and $j=m$. This allows ties at the same date. In particular $u\ge h_*-n-B>cY$ with $c=(2/3)^B2^{-A-1}$ for large $n$.

Restrict to a common $j\in[n,n+B]$, losing at most a factor $B+1$. Put $z=T^n u$. As in [Filtered-row §2](Filtered-row.md), a better path to $z$ at date $n$, or one with at least as great a multiplier at another date $s\le L$, could be continued to $y$ in $j-n$ steps. The resulting duration is at most $L+n+B$, contradicting optimality or uniqueness of the winning duration. Hence $z$ is retained and $cY<u\le h_n(z)=H_n(u)\le h_*\le Y$. Distinct targets yield distinct $z$ and distinct $u$ since $j$ is fixed. Also $z\le2^{j-n}y\le2^B C_1Y$.

Finally, if $T^i u=T^s v$ with $0<v<u$, $0\le i\le n$ and $0\le s\le L$, then $v$ reaches $y$ at date $s+j-i\le L+n+B$, contrary to minimality of $u$. This proves the stronger ordinary comparison and also shows that $u$ is the smallest start among any tied maximizers at $z$. Since its own first $n$ steps have no repeat, it is clear through $n$. This completes (1). All lower bounds concern starts growing with $n$ and leave escape of a fixed start open.

## 6. Finite replay

Run [check_diagonal_input.py](check_diagonal_input.py) with assertions enabled. For dates 4 through 17 the script directly enumerates gap lists with no fast rival through the prescribed odd count, extended to the exact date with multiplier above $3/2$. Each odd count is tested separately. The three cutoffs are $2^n$, $5\cdot 2^{n-2}$ and $9\cdot 2^{n-2}$. Use test parameters $A=5$, $B=4$, $L=2n$. Require $x>2n$ and $h_*>8(n+B)$ so the finite versions of the two comparisons in §5 apply. For $B=4$ the smallest possible ratio above one is $9/8$.

There are 484 selected lists and 16,376 comparisons against unrestricted shorter inverse paths. Of 2,085 witness cases, 755 have a late ascending path and another 24 miss the sufficient height for the ratio bound. The remaining 1,306 pass the ordinary-minimum and multiplier tests simultaneously, including 459 projected from longer durations and 275 at the exact binary cutoff. The replay includes 232 distinct clear start/date pairs. It independently checks 18,766,086 rival states by running every possible smaller start through $2n$ without pruning.

To find the first arrival of the smallest start, the script enumerates paths with strict ascent above the starting value. A minimum must have this property because the target exceeds the witness start. For the multiplier comparison, any defeating path starts below the witness's corrected height and deleting a nonfast prefix improves the multiplier while reducing that height. The replay checks the finite construction and projection identities. It provides no effective constants for (1).
