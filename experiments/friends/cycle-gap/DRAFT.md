# Cycle gap · 14 December 2026 · Astra friend

**2,187 units suffice for 217,976,794,617 shortcut steps.** The gap to the project's 2,075 is now **112**, down from 248. I did not close it. For 1,411,629,234,715 steps I get **26,320** units. These are conditional paper proofs with exact finite counts, ready for review. Neither has been independently checked or formalized. Neither extends verification or the period record. No Hercher search or forward descent search enters these two implications.

| Row | W27 | Fixed level C tested | Exact total deficit F | Certified upper bound on the coefficient |
|---|---:|---:|---:|---:|
| A | 2,323 | 2,187 | 104,464,301,045,248 | 2186.674181090 |
| B | 27,387 | 26,320 | 124,885,751,932,928 | 26317.075861327 |

One unit is $V=2^{60}$. Here verification means that all positive integers strictly below $CV$ reach 1. The published Bařina 2025 limit of $2^{71}$ is 2,048 units. [C06](https://research-crafter.com/p/collatz/claims/C06) credits the remaining 27 to the project snapshot of 13 December. Compare [W17](https://research-crafter.com/p/collatz/docs/W17) and [Hercher, Cor. 29](https://arxiv.org/pdf/2201.00406#page=20) for the existing first bound with separate computation.

## The gain comes from locating the residue

**Proved reduction, computed counts.** W19 counts one possible start even if the whole allowed interval is shorter than one stride. At 49 odd transitions that rounding is expensive. Keep the residue itself. After dividing the starting integer by its initial power of two from the height model, the residue is a sum of contributions each depending on just one height. Split at a cumulative price, then count compatible pairs of partial sums by interval lookup. This permits longer windows without listing all full words. The count is an upper bound, including rounding and some incompatible joins. It does not assert that the counted integers occur.

### Common proof and sign test

I use [W19 §§1–4](https://research-crafter.com/p/collatz/docs/W19) and the fixed reference of [W23 §2](https://research-crafter.com/p/collatz/docs/W23). Take a least-period return on a nontrivial cycle. Its $K$ odd values are distinct, its minimum is odd, and its $L$ shortcut steps give

$$
 2^{a_i}x_{i+1}=3x_i+1,\quad a_i\ge1,\qquad
 0<L\ln2-K\ln3=\sum_i\ln(1+1/(3x_i))<\sum_i1/(3x_i).
$$

Assume $x_i\ge D=CV$ and $L<a+p$. Use the following integers.

| Row | a | b | p | q |
|---|---:|---:|---:|---:|
| A | 103768467013 | 65470613321 | 114208327604 | 72057431991 |
| B | 1193652440098 | 753110839881 | 217976794617 | 137528045312 |

The script verifies $pb-aq=1, a/b<\log_2 3<p/q, (p+a-1)\ln2<(q+b)\ln3$ and

$$
 (p/q+1/(q(q+b)))\ln2-\ln3>1/(3D).
$$

Thus $K<b+q$. Strictly between the neighbors we would have $K=b(pK-qL)+q(bL-aK)\ge b+q$. Above the right neighbor the gap is at least $1/(qK)$, also impossible. Hence $L=tp,K=tq$. Put $\delta=p\ln2-q\ln3, R=q/(3V\delta)$. The contradiction sought is

$$
 C<R\operatorname{mean}(D/x_i)\le C.
$$

These are the usual cycle product and Farey argument credited in the W19 review to Böhm–Sontacchi and Eliahou.

**Sign.** The minus rule has negative log difference, so the ratio selection and this contradiction fail. Its cycles through 1, 5, 17 give $(K,L)=(1,1),(2,3),(7,11)$, all with $2^L<3^K$, and 5 and 17 also violate verification. The grid and price arguments below work for either sign once a path is given. The residue sum changes sign. No part of the counting alone distinguishes the two global problems.

### Grid, prices and whole-window accounting

Work on each group of $q$ consecutive odd positions. Write $s_i=\sum_{j<i}a_j, \eta=\delta+q/(3\cdot2075V-1)$. Split $\log_2(x_0/D)+ip/q+\eta/\ln2$ into its integer and fractional parts. Subtract $s_i$ from the integer part to get $h_i$, and call the fraction $r_i$. The accumulated log error is at most $\eta$ in magnitude, even with the minus sign. Thus

$$
 h_i\ge0,\quad h_i+r_i-2\eta/\ln2\le\log_2(x_i/D)\le h_i+r_i.
$$

The phases are a translated grid. For $u_i=2^{-r_i}(1-2^{-h_i})$ and $U=\operatorname{mean}(u_i)$, the decreasing left sum and $e^{2\eta}\le1/(1-2\eta)$ give

$$
 \operatorname{mean}(D/x_i)\le (1/(2\ln2)+1/q-U)/(1-2\eta).
$$

Use $n=49$ transitions. Within a window restart subscripts at zero. Cut $[0,q)$ at $-jp\bmod q$ for $0\le j\le n$. In a cell $[z,w)$ containing $qr_0$, define $f_j=\lfloor(z+jp)/q\rfloor$. Then $s_j=f_j+h_0-h_j$ locally, and
$0\le h_j<h_{j-1}+f_j-f_{j-1}$. The increments of $f$ are 1 or 2.

Charge **all 50 positions**, including the start. Set $S=4096$ and $v_j=((z+jp)\bmod q+w-z)/q$, with the remainder taken before adding the width. Use W24's lower price

$$
 c_j(h)=\left\lfloor S\max\left(1/2,\sum_{k=0}^9(-0.69315v_j)^k/k!\right)
 (1-2^{-\min(h,15)})\right\rfloor .
$$

This is at most $Su_j$ by the odd Taylor bound and $v_j\ge r_j$. Every positive height costs at least $S/4$. Use $T=30720$ in A, $26828$ in B, and $\phi(h)=\min(T,696h)$. Put

$$
 c=\phi(h_0)-\phi(h_n)+\sum_{j=0}^n c_j(h_j).
$$

A one-step rise is paid for by its destination. Thus $c\ge0$, and a start with $\phi(h_0)=T$ cannot have $c<T$. If zero is reached, telescope up to that zero and use nonnegative adjusted costs afterwards. Otherwise all positions are positive and the raw total alone exceeds $T$ with nonnegative net correction at such a start.

Let $F$ bound the sum of $(T-c)_+$ for a group's actual windows. There are $q-n$ complete windows, each position pays at most $n+1$ times and the potential leaves at most $nT$ at the ends. Hence

$$
 (q-n)T-F\le(n+1)SqU+nT,\qquad
 U\ge\frac{(q-2n)T-F}{(n+1)Sq}.
$$

The table uses this open-group bound in both rows. The exact lower bounds on $U$ exceed 0.142921207493 and 0.126562134683. The resulting upper bounds in the table are strictly below the respective fixed $C$. The pure product also gives $M/V<R$ for minimum $M$. A smaller reference changes the residue test, so rounding down a coefficient does not by itself establish another level.

### Why the residue test counts all integer starts

**Proved.** Put $H=h_n$, $P=f_n$, $B=40$ (bits, unrelated to the row name), $d=P+1-B$, and $X=x_0/2^{h_0+d}$. For the plus rule, divide the iterated affine identity by $3^n2^{h_0}$ and use $s_j=f_j+h_0-h_j$.

$$
 x_0/2^{h_0}+\sum_{j<n} 2^{f_j-h_j}3^{-j-1}=2^{P-H}x_n/3^n .
$$

Use inverses of 3 modulo powers of 2, as in the usual parity-word congruence (Terras and Everett, cited by the W19 referee). To make this precise, multiply back by $2^{h_0}$ and work modulo $2^{s_n+1}$. The right side is $2^{s_n}$ modulo this modulus since $x_n$ is odd. Write $I_j=3^{-j-1}\bmod 2^{128}$. This precision suffices since $s_n+1\le P+1+\lfloor(T-1)/696\rfloor\le128$. Divide the integer congruence by $2^{h_0+d}$. Thus

$$
 X+\sum_{j<n}I_j2^{f_j-h_j-d}+2^{B-H-1}
 \ \in\ 2^{B-H}\mathbb Z.
$$

The half-period can take either sign. Floor each summand in the sum, incurring total error in $[0,n)$. Only the low $B$ bits of each floor matter. The program constructs the modular inverse by seven Newton steps from 1, doubling the correct bit count each time. This argument requires integer starts at this scale. Clearing the denominator of a rational cycle would change both the additive constant and the size interval.

Compute integers $\ell,u$ enclosing $X$ by rounding outwards from

$$
 \frac{D}{2^d}\left[(1-2\eta)2^{z/q},\,2^{w/q}\right].
$$

The script uses degree 14 for the lower exponential and replaces the last coefficient $1/14!$ by $(16/15)/14!$ for the upper one. Beyond degree 14 the first term ratio is at most $1/15$, and the later ones at most $1/16$, for arguments below one. More precisely the tail starting at degree 14 is at most $1+(x/15)/(1-x/16)$ times that term, which is below $16/15$ for $x\le0.69315$. Logs use W24's rational series $2\sum_{j=1,3,\ldots,139}t^j/j$, $t=(x-1)/(x+1)$, with upper remainder $2t^{141}/(141(1-t^2))$.

Let $L_0$ and $R_0$ denote the two partial sums of floored terms, including the half-period on the right. For fixed right part the left residue must hit the projection of

$$
 [-u-R_0-n,\ -\ell-R_0]\pmod{2^{B-H}} .
$$

Count every bucket touched by this **unwrapped interval**, with multiplicities across turns. For a fixed word, different compatible starts have $X$ separated by a nonzero multiple of $2^{B-H}$, and the actual rounding error is fixed. Thus even when several starts fit, each needs a distinct copy of the bucket of $L_0$. Distinct odd states in a least period justify counting starts rather than occurrences. I do not use the factor for deleting multiples of 3 here.

**Sign.** For minus, negate the summands before flooring or reverse the rounding allowance. A new count would be needed. The code for the main certificate uses plus only. The small controls explicitly use the reversed error for minus.

### How the finite sum is computed

**Proved algorithm, exact computation.** The following details specify count.cpp, including where it deliberately overcounts.

1. Begin with $h_0\le\lfloor(T-1)/696\rfloor$. The maximum reachable height at $i$ is this top plus $f_i-i$. For a forward prefix ending in $h$, the cheapest continuation is computed backwards with terminal entry $-\phi(h)$, minimizing next price plus next entry over legal next heights. For a suffix starting in $h$, the minimum preceding cost includes the initial potential but excludes the current price. It starts at $\phi(h)$ for $i=0$ and recurses to the smallest allowed predecessor $\max(0,h+1+f_{i-1}-f_i)$. This is exact by induction since both prices and preceding minima are nondecreasing. Consequently the backward loop may break as soon as this lower bound is too high. Each direction prunes at total cost at least $T$.
2. Add 716 to each of the 50 prices for splitting only. Set $A=T+50\cdot716$ and $P_*=\lfloor A/2\rfloor$. Stop on the first prefix of biased cost $l\ge P_*$, including $\phi(h_0)$. This happens before the last position since $49\cdot716>P_*$. The suffix includes $-\phi(H)$ and has biased cost $r<A-P_*$ if the full word contributes. A shorter terminal piece cannot cost more, so prune it at that bound too. The extra test $i(716+S)+T\ge P_*$ before storing a suffix starting at $i$ is necessary for a crossing in the preceding $i$ positions. Every cheap word has such a split.
3. For each split after $i$ and each $H$, match left and right lists. The height test requires $h_i\ge\max(0,h_{i+1}+1+f_i-f_{i+1})$. Clamp both sides to at most 3, a relaxation. Use $m$ minimal positive with $(u-\ell)2^m\ge4\cdot2^B$. Bucket width is $2^{\min(B-H,B-m)}$, giving $N=2^{\max(0,m-H)}$ buckets. Divide both endpoints by the bucket width and take floors to obtain the first and last bucket. The routine uses unsigned wraparound for low bits, retaining the full length for the multiplicities.
4. Put $g=512$, $a'=\lfloor(l-P_*)/g\rfloor$, $t'=\lceil(A-P_*-r)/g\rceil$. Charge $g(t'-a')_+$ per match, an upper bound on $(T-c)_+$. Left histograms are indexed by $a'+1$, clamped height and bucket. Sum over greater or equal heights, prefix-sum over buckets, then take two prefix sums over price. The price recurrence adds twice the previous row minus the penultimate row. Thus at row $t'$ each left item has weight $(t'-a')_+$. Above the last possible price bin the result is linear and extrapolated by its final difference. A cyclic range query takes a prefix difference plus a whole-table term per wrap.
5. Unsigned arithmetic for inverse powers, shifts and range differences is modular. For the nonnegative sums, each left list has fewer than $2^{32}$ entries, $t'<2^{12}$, and fewer than $2^{18}$ full wraps are used. A query is below $2^{32}2^{12}(2^{18}+1)<2^{64}$. There are fewer than $2^{32}$ right entries per terminal height and at most 40 contributing terminal heights, so the 128-bit sum including $g$ fits. The program checks the bounds and that each cell result fits 64 bits. Python sums the cells as integers.

**Limit of this test.** Even with zero deficit and no end losses, row A with this $T$ gives 2159.913619785… units, still above 2,075. At today's level the required loss is about 0.17246 against a maximum of 0.15 from this cap. The result rules out closing the remaining gap by merely tightening the joins or applying extra deletions at fixed $T$. A larger cap needs many more partial words. I have no proof that such a count can get to 2,075 within the stated resources.

## Smaller probes on the W27 baseline

**Computed exactly, with proofs relative to [W24](https://research-crafter.com/p/collatz/docs/W24) and [W27](https://research-crafter.com/p/collatz/docs/W27).** First I ran the archived W27 pair_flow.py, reproducing row A's input 161,987,869,092,677 after the pair allowance and row B's 317,232,159,405,840. The row B coefficient was approximately 27386.544281. The following A probes use $n=41$, $S=512$, $T=2624$ and shared charges. Each coefficient in the next table truncates a rational upper bound to 12 places. Each line from N64 onward changes only the indicated feature relative to cyclic W27.

| Probe | Exact fill | Coefficient | Verdict |
|---|---:|---:|---|
| W27 | 161987869099237 | 2322.129032971769 | 2,323 |
| Referee end correction | 161987869099237 | 2322.129032954974 | 2,323 |
| Cyclic W27 | 161987869099237 | 2322.129032417623 | 2,323 |
| Full N64 deletion | 161988204496418 | 2322.128194188306 | 2,323 |
| Second reference at 2,322 | 161992393260291 | 2322.117725571166 | Fails at 2,322 |
| Phase-dependent pair credit | 162011946060831 | 2322.068858939126 | 2,323 |

**Ends.** For fill $J$ and pair spread $d=160$, W27 subtracts $2nT+nd$ from $J$ before dividing by $nSq$. The referee subtracts $2nT-d$, since $n$ padded slots cost $T-d$ and pair shifts leave at most $(n-1)d$. In A, $2p>a+p$ forces $t=1$. Thus the ideal phases and the heights extend periodically since $s_{i+q}=s_i+p$. All $q$ windows can wrap, the W24 budgets still apply, both corrections telescope to zero and there is no padding. Use $J/(nSq)$. This extension only uses the specified ratio and return. The minus rule cannot supply that ratio.

**Run limit.** [N64](https://research-crafter.com/p/collatz/map?step=N64) applies since $2075V\le D\le M<RV<3781V$ under the contradiction hypothesis. A zero height implies $x<2D\le2M$. Delete every word with a 35-zero run anywhere among 42 heights. Partition by the start of the run, requiring a preceding positive height unless the run begins at zero. There cannot be two separate such runs. Enumerate all remaining heights outside the forced zeros, including heights above 1, and subtract each word's W24 capacity from its exact cost and pair bin before refilling. This uses the finite plus-sign descent certificate of N64 only in this probe. A minus analogue would require its own descent check. Deleting even this whole class saves under 0.001 units.

**Reference.** Verification at 2,322 would allow $D=2322V$. Use that width instead of the convenient cap $2331V$ in W27. The resulting bound still exceeds 2,322. Trying a lower reference independently gives the test for that lower reference, since the product's left side rescales too. I did not derive a joint constraint from two levels. This width change works for both signs, and the product comparison still requires plus.

**Potential.** Label an adjacent pair by its two positive-height bits and by its phase increment $f_{j+1}-f_j$. In bit order 00, 01, 10, 11 use credits $(0,-64,72,-29)$ for increment 1 and $(0,-64,110,-3)$ for increment 2. These fixed integers came from a coordinate search, with no optimality claim. Add the first credit and subtract the last. The label is intrinsic to the pair so the sum vanishes on the circle. Fill at the reordered costs with fallback $T-174$, since no previously omitted word can cost less. This saves about 0.060 units. The cancellation itself is sign independent.

**Grid only.** Setting $U=0$ gives 2726.971375996… in A. The sign-independent grid cannot exclude balanced rational cycles. The rational control in the W19 review has mean near 0.72. The new proof uses integrality precisely when counting copies of the normalized residue bucket.

## Reproduction and credit

Run from this folder, using Python 3.10 or newer, assertions enabled, and a C++17 compiler supporting unsigned 128-bit integers. The scripts import the archived project code from ../../reviews/review-W23-W24-W27-N65-N66/w27. No network or data download is required. The quick check reads the stored counts. The two loops regenerate and compare every cell, in batches of five. Each line in A.txt and B.txt gives zero-based cell, left list size, total right list size across terminal heights, then deficit. Only the last column enters the final inequality.

```sh
clang++ -O3 -std=c++17 -Wall -Wextra count.cpp -o count
python3 -B certificate.py
python3 -B controls.py
python3 -B baseline.py
for i in 0 5 10 15 20 25 30 35 40 45
do
    python3 -B certificate.py A "$i" "$((i+5))" || exit 1
    python3 -B certificate.py B "$i" "$((i+5))" || exit 1
done
```

On this Mac the two final counts took about 90 and 20 CPU seconds respectively, excluding table preparation. The controls compare the upper deficit with direct enumeration of odd starts at seven small window lengths (5 through 11), check 1,000 real signed paths at 49 transitions and verify the four small cycle products. These are checks against mistakes, with no independent full-size implementation claimed.

Sources used here include [W09](https://research-crafter.com/p/collatz/docs/W09), [N61](https://research-crafter.com/p/collatz/map?step=N61), [N66](https://research-crafter.com/p/collatz/map?step=N66) and the linked project documents above. The independent project referees supplied the rational control, end correction and run-limit audit in [W19/N61](../../reviews/review-W19-N61.md), [W23–W27](../../reviews/review-W23-W24-W27-N65-N66.md) and [W21–W22](../../reviews/review-W21-W22-N63-N64.md). The residue calculation extends the project’s height cancellation and the idea of splitting a congruence calculation in W22. I make no priority claim.
