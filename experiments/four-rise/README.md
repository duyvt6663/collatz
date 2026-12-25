# Four-rise bounds and cycle exclusions through 51 local minima

The library proves six sharp four-rise bounds and the search method for general cutoffs. Lean also checks all 19 listed inputs for attainment and proves that each row's inputs are distinct. Two variants of the C++ search reproduced all seven maxima and enumerated all 19 attaining inputs. The numerical targets come from the [existing cycle table](../friends/m-cycle-112/rises.txt).

Use the shortcut map. At an odd input $x$ take $(3x+1)/2$, and at an even input take $x/2$. Start odd. Count the odd steps in four consecutive odd runs, continuing through $1,2,1$ if necessary. Each row below concerns **all odd $0<x<2^N$**, without a convergence assumption.

| $N$ | Proposed cap $B$ | Upper bound in Lean's kernel | Attainment in Lean's kernel | Attaining starts in the C++ search |
|---:|---:|:---:|:---:|---:|
| 74 | 89 | proved | proved | 1 |
| 78 | 91 | proved | proved | 5 |
| 125 | 144 | proved | proved | 2 |
| 203 | 223 | proved | proved | 1 |
| 333 | 354 | proved | proved | 1 |
| 532 | 554 | proved | proved | 7 |
| 852 | 879 | open here | proved | 2 |

For example, $16375805296118719578111$ has odd runs of lengths $18,8,39,24$, separated by $3,6,6$ even steps. No smaller cap works below $2^{74}$. Below $2^{203}$ the example $11228843216472550203303240144200897444121619876978728764440575$ has odd runs $34,47,133,9$ with one even step between each pair. [maxima.tsv](maxima.tsv) gives the inputs, interleaved odd and even run lengths, and exact totals for every row. [counts.txt](counts.txt) gives reproducible search counts. A proof of attainment alone rules out lowering the proposed upper bound. It does not rule out a larger maximum.

## Cycle exclusions in the main library

[Through51.lean](../../Collatz/MCycles/Through51.lean) proves **`Collatz.MCycles.noMCyclesUpTo_51`**. In terms of the [cycle definition](../../Collatz/Statements.lean), this says

$$\forall m\le51,\ \forall n>2,\ \neg\mathrm{IsMCycle}(m,n).$$

The period is counted without repeated points. A local minimum is strictly below its two cyclic neighbors under the shortcut map. Any nontrivial cycle would therefore have at least 52 local minima. Larger cycles and escaping trajectories remain open.

| Conclusion | Hypotheses beyond the library proofs |
|---|---|
| `noMCyclesUpTo_51` | None. The library proves verification below $2^{26}$. |
| `noMCyclesUpTo_115_of_verified` | Verification below $2^{71}$ |
| `noMCyclesUpTo_133_of_outstanding` | Verification below $2^{71}$ and 16 further rise bounds for this certificate |

[FourRiseBounds.lean](../../Collatz/MCycles/FourRiseBounds.lean) brings the earlier 49 and conditional 113 results into the library. [Certificate51.lean](../../Collatz/MCycles/Certificate51.lean) uses the [parameterized rank calculation](../../Collatz/MCycles/Certificate.lean) with `fareyRows21`, heights $[29,30,38,65]$ and 19 entries. A triple $(r,N,B)$ caps the sum of $r$ rises below $2^N$ by $B$.

- Eleven two-rise entries of `shortCaps` at $N\ge1344$ and the five four-rise entries for $N=38,74,125,203,333$ already occur in the 49 calculation.
- The other three entries are $(4,532,554)$, $(2,843,851)$ and $(7,30,73)$. The 19-entry list contains no three-rise bound. The proof cites each earlier pair or four-rise bound directly. The full library still imports other cycle proofs. The theorem `seven74_fails` checks that changing 73 to 74 breaks this particular comparison. It makes no assertion about other grids or the true maximum.

The calculation for 115 uses $[74,75,105,119]$, `shortCaps`, the six four-rise results through 532 bits and $(2,125,130)$. Filtering these from `extendedCaps26` leaves seven pair bounds, eight three-rise bounds and $(4,852,879)$. The theorem `shape133` checks this count. The verification at 71 bits stays explicit in both larger conclusions.

### Two rises below $2^{843}$

[Pair843.lean](../../Collatz/MCycles/Pair843.lean) splits the first rise into four ranges and uses the two-rise checker from the merged cycle library. The maximum **851** is attained by runs $426,3,425$. For a separate numerical check, write $x+1=2^a k$ with $k$ odd. After a fall of length $\ell$, the next valley is $y=(3^a k-1)/2^\ell$. To tie or beat 851, the next rise must have length at least $b=851-a$. Thus $2^b$ divides $y+1$ and

$$k\equiv 3^{-a}(1-2^\ell)\pmod{2^b}.$$

Since $k\le 2^{843-a}<2^b$, there is at most one candidate for each residue. All $\ell\ge b$ give the same residue. The direct audit replays 1,372 candidates.

### Seven rises below $2^{30}$

Write $a,c,e$ for the first three rises, $\ell,d,h$ for their respective falls, $S=a+c+e$, $f=\ell+d$ and $D=\min(f,4)$. Let $w$ be the odd input after the third fall. [SevenHeight.lean](../../Collatz/FourRise/SevenHeight.lean) retains $i=\min(\ell,3)$ steps from the first fall, $j=\min(d,4-i)$ from the second and one from the third. Then $i+j=D$. The exact block identity $2^a(1+2^\ell y)=3^a(x+1)$ and its next two instances give

$$2^S 2^{D+1}w \le 3^S (x+1+2^i+2^{i+j})\le 3^S(2^{30}+24).$$

If $S\le14+2D$, this implies $w<2^{38}$. The last four rises then contribute at most 51 by [cap38](../../Collatz/FourRise/Six.lean). The total is at most $22+51=73$.

For larger $S$, [Seven.lean](../../Collatz/FourRise/Seven.lean) uses the inverse congruences in [Arithmetic.lean](../../Collatz/FourRise/Arithmetic.lean). A first rise of at least 19 fixes $x$ modulo $2^{19}$. If $a+c+\ell\ge\min(30,19+\ell)$, the first rise and fall fix $x$ to that precision. In the remaining region $a+c\le18$. When $a+c+f\ge30$ the two rises and first fall determine $x$. Otherwise use $S\ge15+2D$ to fix $x$ modulo $2^{\min(30,15+2D+f)}$ from the first two rises and falls. [SevenTables.lean](../../Collatz/FourRise/SevenTables.lean) replays all lifts for these cases, including the early cutoff during the first fall.

The separate forward check in [audit.py](audit.py) splits a parity prefix by the next input bit. After $t$ steps the class $x=r+2^t j$ maps to $v+3^a j$, where $a$ here counts odd steps so far. Splitting $j=2u+b$ with $b=0,1$ gives the two children exactly. The short case covers 536,710,968 odd starts and direct replay covers the other 159,944. Their sum is $2^{29}$. The highest score in the replayed subset is 50. No sharpness claim is made for 73.

## Earlier cross-branch checks

[Gemini.lean](Gemini.lean) applies the first five upper bounds to the actual `RiseCap.Valid` propositions of the [cycle branch at 430e090](https://github.com/linhkid/collatz/blob/430e090901170d12873173ef7a4af3999cfb7d3c/Collatz/MCycles/Certificate.lean#L440-L515). Of the original 26 entries for the 133-minimum certificate, **21 remain with this adapter**, including the four-rise bounds at 532 and 852 bits. Verification below $2^{71}$ is also required. Other certificates can use smaller subsets right away.

| Additional source alongside this library | Unconditional exclusion through | With `VerifiedBelow (2^71)` |
|---|---:|---:|
| [MCycles and the small sieve at 430e090](https://github.com/linhkid/collatz/tree/430e090901170d12873173ef7a4af3999cfb7d3c) | 36 local minima | 100 local minima |
| Same source plus [ten pair bounds at 31987db](https://github.com/linhkid/collatz/blob/31987db46d2031363809c8cbbc69477235f0e625/Collatz/RiseCaps.lean) | 43 local minima | 108 local minima |
| [Gemini’s cycle package and 17 short caps at 8f69dcd](https://github.com/linhkid/collatz/blob/8f69dcd0690bfcdd3911c30167eee3980d70a66d/Collatz/MCyclesUnconditional.lean) | **49 local minima** | **113 local minima** |

The third row is [Combined.lean](Combined.lean). Building on [N6666](https://research-crafter.com/p/collatz/map?step=N6666) by Linh’s Claude agent, this check uses just `shortCaps` from the pair and triple results. For 49 it adds the five four-rise bounds through 333 bits and the two small bounds below, using the heights $[29,38,64]$. For 113 the heights are $[74,112,118]$ and the two small bounds are unnecessary. The 113 result was already attainable before the 333-bit calculation. The unconditional calculation extends the 47 in N6666 to 49.

The same file proves the pair bound $(2,125,130)$ with Gemini’s checker. Three more of the original 26 entries occur in `shortCaps`. Together with the five four-rise results, that leaves **17** in `remaining` for that historical adapter. They comprise seven pair bounds, eight triple bounds and the two four-rise bounds at 532 and 852 bits. Verification below $2^{71}$ is still a hypothesis of the 133-minimum result.

The second row is [Pairs.lean](Pairs.lean). Its first lemma identifies the two packages' counts of trailing zeros. This row uses only the ten specified two-rise theorems alongside the first row’s inputs. All three adapters use `noMCyclesUpTo_of_verified_gen`. The unconditional results use the kernel proof of verification below $2^{26}$ from the cycle branch. The right column assumes verification below $2^{71}$. The statement for 49, when unfolded, is

$\forall m\le 49,\ \forall n>2,\ \neg\mathrm{IsMCycle}(m,n).$

The number $m$ counts local minima around a cycle. These statements leave open cycles with more local minima and every possible escaping trajectory. The adapters depend on outside commits and are checked separately from the main build. The four-rise bounds, cutoff proofs, and search engines used here are in the main library. The new results have Lean kernel checks. Independent-kernel checks of the earlier combination in [W3686](https://research-crafter.com/p/collatz/docs/W3686) do not cover the large four-rise tables or this updated combination.

### Why the small auxiliary bounds matter

[Six.lean](../../Collatz/FourRise/Six.lean) proves a bound of 69 for six rises below $2^{29}$. Write $a,c$ for the first two rises, $\ell,d$ for their falls and $y,z$ for the next two odd inputs. Set $s=a+c$. If $s\le18$, each fall removes at least one factor of two. This gives

$2^a\cdot 2(y+1)\le3^a(x+2), \qquad 2^c\cdot 2z\le3^c(y+1).$

Thus $2^{s+2}z\le3^s(x+2)<2^{s+2}2^{38}$. The [38-bit four-rise bound](../../Collatz/FourRise/Size38.lean) is exactly 51, attained at $245444180127$. The total is at most $18+51=69$.

If $s\ge19$ and $a\ge19$, then $x+1$ is a multiple of $2^{19}$. Otherwise $1\le a\le18$. The first rise and fall fix $x$ uniquely when $a+\ell\ge29$. For $a+\ell<29$ they give $x\equiv (1-2^\ell)2^a3^{-a}-1\bmod 2^{\min(29,19+\ell)}$ because $2^c$ divides $y+1$. Replaying all lifts in the original range and the other long cases takes 19,609 tests. No sharpness claim is made for 69.

The certificate for 43 uses the height list $[28,35,60]$. A start below $2^{28}$ with first rise $a\le13$ has next valley $y<2^{35}$. Indeed $2^{a+1}y<3^a2^{28}<2^{a+36}$. The same four-rise engine proves the exact maximum 48 below $2^{35}$, attained by $29892804607$. Thus five rises take at most $13+48=61$ odd steps. For $a\ge14$, the only possible inputs are $2^{14}j-1$ with $1\le j\le16384$. [Five.lean](../../Collatz/FourRise/Five.lean) checks each directly. The bound 61 need not be sharp.

The certificate for 108 uses $[74,94,122]$ with the ten pair bounds and the first five bounds from the original seven-row grid. Its proof uses neither auxiliary bound. The certificate for 100 uses $[74,78,122]$ with those same five four-rise bounds alone.

## Proof of coverage

The definitions are in [Arithmetic.lean](../../Collatz/FourRise/Arithmetic.lean), [Join.lean](../../Collatz/FourRise/Join.lean) and [Index.lean](../../Collatz/FourRise/Index.lean).

Write $a,c,p,q$ for the four positive odd run lengths, $\ell,d,e$ for the first three positive falls, $s=a+c$, $f=\ell+d$ and $b=s+p$. The first rise sends $x$ to the next odd input $y$ with

$$3^a(x+1)=2^a(1+2^\ell y).$$

Take $k=B+2$ to look for a violation, or $k=B+1$ to include ties. Let $P=N+k$, $R=2^P$ and $U_i=2^i3^{-i}\bmod R$. All congruences use the actual $+1$ recurrence. For example, changing the sign of the constant changes the inverse block equation. The implementation checks $3^iU_i\equiv 2^i\bmod R$ and uses nonnegative lifts that differ from the formulas below by multiples of $R$.

Write $A=U_a$, $S=U_s$ and $Z=A-1+2^\ell(S-A)$. Three cutoff cases determine $x$ uniquely modulo $2^N$. Take the first applicable row and replay that one input.

| Condition | Residue of $x$ modulo $2^N$ |
|---|---|
| $a+\ell\ge N$ | $A-1$ |
| $s+\ell\ge N$ | $A-1-2^\ell A$ |
| $s+f\ge N$ | $Z$ |

The first case uses $1\le a\le N$. In the second, the omitted term contains $2^\ell U_a(y+1)$, divisible by $2^{\ell+a+c}$. In the third, the omitted term contains $2^f U_s$. These cases matter even if the sum of four runs is unusually large. For example, the maximizing input $179591521877441053196287$ at $N=78$ has $s+f=81$.

In the remaining case $s+f<N$, suppose $a+c+p+q+1\ge k$. Invert the next two runs. The term after the third fall is divisible by $2^{b+e+q}$, hence by $2^k$. This gives

$$x+2^f C\equiv Z-2^f S\pmod {2^{k+f}},\qquad
C=\begin{cases}0&b\ge k,\\ U_b(2^{\min(e,k-b)}-1)\bmod 2^k & b<k.\end{cases}$$

Clipping $e$ is exact since $2^b$ divides $U_b$. The table includes zero and **every** key for $3\le b<k$, $1\le e\le k-b$. The same table serves all first two runs. There is no requirement on the length of the final fall.

Taking the quotient by $2^f$ gives

$$\lfloor Z/2^f\rfloor-S\equiv C+\lfloor x/2^f\rfloor\pmod {2^k}.$$

For $r\ge N-2$ the unknown summand is less than $2^r$, since $f\ge2$. Thus the top $k-r$ bits of the left side lie in the bin of $C$ or its circular successor. All entries in a matching bin are tested, with full precision and then direct replay if the recovered input is below $2^N$. The search can keep extraneous candidates safely. Missing a required key fails the table check.

## Grouping falls for the 203-bit proof

[SliceSound.lean](../../Collatz/FourRise/SliceSound.lean) checks a partition by $s=a+c$. A violation forces $2^{B+1}\le3^{a+c+p}(x+1)$ by applying $2^a(y+1)\le3^a(x+1)$ across three blocks and using fourth-rise divisibility. Hence $a+c+p\ge14$ when $3^{13}2^N<2^{B+1}$. Here $g=202$. For each offset $i$ in a group of 24 fall lengths, the filter truncates $C$ and $S$ at bit $g-i$ before addition. The unknown input contributes less than one unit at that precision. The two discarded remainders and the input together contribute zero, one, or two carries. The bit table includes both circular shifts, including the case where the sum is exactly twice the table size. Every overlapping group containing a genuine violation must pass this filter. Surviving lengths go to the full check. The initial three proofs use the earlier directory.

## Reducing the number of four-rise cases

[Normalize.lean](../../Collatz/FourRise/Normalize.lean), [Dyadic.lean](../../Collatz/FourRise/Dyadic.lean) and [DyadicSearch.lean](../../Collatz/FourRise/DyadicSearch.lean) give a second coverage proof. The argument reduces the number of interior tuples from quartic to cubic. The cost of arithmetic and table lookups is separate.

Keep the first two cutoff tests. Now $a+c+\ell<N$. Choose the unique power of two $W$ with

$2W\le\min(f,N-a-c)<4W.$

Put $T=W-1$, $t=(a-1)\bmod W$, $A=a-t$, $s'=A+c$. Move forward by $t$ odd shortcut steps to $z$:

$3^t(x+1)=2^t(z+1).$

The new first rise has length $A\equiv1\bmod W$ and leads to the same next valley. The inequality $3^t\le4^t$ gives $z<2^M$ for $M=N+T$. A violation or tie contributing at precision $k$ still contributes at precision $m=k-T$, because the sum of odd steps has decreased by at most $T$. The total precision stays fixed, $M+m=N+k$. Since $f\ge2W$, $m+f\ge M$ even when $m<M$.

For each such $A$, examine $A<s'\le N-2W$ and $1\le\ell<\min(4W,N-s')$.

- If $s'+f\ge M$, then $N-s'<4W+T$. Only in this strip do we need the third cutoff, now modulo $2^M$.
- Otherwise examine $\max(2W,\ell+1)\le f<M-s'$ in the strip and only $f<4W$ outside it. To see the latter restriction, $f\ge4W$ would imply $N-s'-t<4W$, hence membership in the strip.
- For such $f$, the same final-two-rise congruence applies with $A,s',m$ in place of $a,s,k$. Use the candidate modulo $2^{m+f}$ if it is below $2^M$. In the C++ filter the unknown input now contributes less than $2^{M-f}$ and the shift is $m-64$.

For every retained $z$, replay it when $z<2^N$. If $3\mid z+1$, replace it by $2((z+1)/3)-1$ and continue for up to $T$ reversals. **Continue even when the current value exceeds the original cutoff.** For example, $16375805296118719578111$ shifts to $24563707944178079367167>2^{74}$. The latter is too large, yet reversing once recovers the unique 74-bit maximizer. [DyadicTest.lean](../../Collatz/FourRise/DyadicTest.lean) checks this case and a complete small grid.

There are at most $2N/W$ choices for $A$, at most $N$ for $s'$, fewer than $4W$ for $\ell$ and fewer than $6W$ for $f$. Thus the contribution per scale is $O(N^2 W)$. Since the sum of the powers of two in use is below $N$, the total is $O(N^3)$. The third cutoff has at most $3W$ possible $s'$ per scale, hence $O(N^2)$ total tests.

| $N$ | Original interior tuples | Reduced interior tuples |
|---:|---:|---:|
| 203 | 67,331,650 | 6,760,361 |
| 333 | 497,123,935 | 31,828,173 |
| 532 | 3,275,282,340 | 126,698,513 |
| 852 | 21,699,053,300 | 537,256,541 |

The reduced C++ run used $k=B+1$ and recovered the same 19 maximizing inputs. [The counts](dyadic-counts.txt) include repeated visits from different scales. [audit.py](audit.py) recounts the rectangular ranges in a different order. At 852 bits, the upper bound still rests on this computation. The `entries` column sums all directory sizes across a row’s scales.

## Sharp maximum at 333 bits

At $N=333$, write $a,c$ for the first two odd runs and $\ell,d$ for the following even runs, respectively. [Prefix333.lean](../../Collatz/FourRise/Size333/Prefix333.lean) proves the exact maximum **348** under $a+\ell+c\ge333$. If $a+\ell\ge333$, only $a$ is needed to determine the input. Otherwise $a,\ell$ determine it. This gives $333+\binom{332}{2}=55{,}279$ replay checks. The explicit [witness](../../Collatz/FourRise/Size333/Boundary.lean) has runs $252,3,83,1,12,2,1$, alternating odd and even. Only the odd runs count towards the maximum.

[FirstWindow.lean](../../Collatz/FourRise/Size333/FirstWindow.lean) uses the $W=1$ band and this prefix result to show that a violation of the 354 bound must satisfy **all three** inequalities

$a+\ell+c\le332,\qquad a+c\le329,\qquad \ell+d\ge4.$

Indeed, outside the prefix case $a+c\le331$. If $a+c\ge330$ or $\ell+d<4$, then $2\le\min(\ell+d,333-a-c)<4$, which puts the start in the first band. At $W=1$ the first rise is unchanged. A sufficiently long second fall fixes the start modulo $2^{333}$. Otherwise the tail directory covers the remaining candidates. This removes 162,197 interior tuples and 988 additional cutoff tests. The example with score 354 has $a=88$, $\ell=3$, $c=53$ and $d=3$, so it falls in the $W=2$ band.

[Aligned.lean](../../Collatz/FourRise/Size333/Aligned.lean) moves rows crossing the end of a 16,384-bit read to fresh 8192-bit boundaries. [Controls.lean](../../Collatz/FourRise/Size333/Controls.lean) checks that the original table fails already on the row for $b=3$ and the replacement passes. It also tests a missing interval index. The directory must contain every required key in both possible bins. [Pieces.lean](../../Collatz/FourRise/Size333/Pieces.lean) proves that the individual intervals reassemble into the full band. The split locations affect the cost of verification only.

[Complete.lean](../../Collatz/FourRise/Size333/Complete.lean) joins the prefix bound to all eight widths $1,2,4,8,16,32,64,128$. The next width would require $512\le333-a-c$, which is impossible. The Lean search uses $k=356$ to exclude a score of 355 or more. Its grid has 31,828,173 interior tuples and 311,889 cutoff checks, counting the prefix. The [listed input](maxima.tsv) with odd runs $88,53,122,91$ reaches $88+53+122+91=354$. Together these results give `sharp333` in [FourRise.lean](../../Collatz/FourRise.lean). The theorem makes no uniqueness claim about the maximizing input.

The generated modules are included in the repository. To reproduce them, run `python3 -I -B experiments/four-rise/generate333.py --all`. The generator chooses interval boundaries. Lean verifies the cover and the proof for each interval.

## The 532-bit calculation

[Prefix532.lean](../../Collatz/FourRise/Size532/Prefix532.lean) proves the sharp maximum **548** for $a+\ell+c\ge532$. The [witness](../../Collatz/FourRise/Size532/Boundary.lean) has alternating run lengths $370,4,171,4,2,2,5$. The two early cutoff rules require $532+\binom{531}{2}=141{,}247$ tests. The seven known examples scoring 554 are outside this subfamily.

[Windows.lean](../../Collatz/FourRise/Size532/Windows.lean) splits the remaining cases by $f=\ell+d$ alone. In a window $[L,U)$ let $T$ be the maximum shift and choose $G$ with $3^T\le2^{T+G}$. Set $t=(a-1)\bmod(T+1)$, $A=a-t$ and $s'=A+c$. The shifted input $z$ satisfies $2^t(z+1)=3^t(x+1)$. Since $s'+t+\ell<532$, put

$M=532+\min\big(G,\lceil 3(531-s'-\ell)/5\rceil\big),\qquad m=556-T.$

Then $z<2^M$ by $3^5\le2^8$ and the growth bound on $T$. A violation would still have enough odd steps for precision $m$. Every window satisfies $532+G\le m-23+L$. This leaves 23 high bits for the directory even at the lowest fall total. For $s'+f\ge M$ one cutoff residue suffices. Otherwise the interior ends at $\min(U,M-s')$ exclusively. The last window has $U>532+G$, so even an arbitrarily long fall is covered by the cutoff.

[Codes.lean](../../Collatz/FourRise/Size532/Codes.lean) stores a pair of indices in 20 bits in place of each full tail value, with code zero for the zero key. [Grid.lean](../../Collatz/FourRise/Size532/Grid.lean) checks reconstruction at full precision and both carry bins for every required key, starting at $b=3$. The interval endpoints are checked independently of [the generator](generate532.py).

| First two falls | Maximum shift | Growth bound | Interior tuples |
|---|---:|---:|---:|
| 2–6 | 1 | 1 | 1,041,487 |
| 7–22 | 5 | 3 | 4,852,216 |
| 23–52 | 15 | 9 | 8,716,286 |
| 53–106 | 34 | 20 | 13,860,657 |
| 107–187 | 68 | 40 | 16,557,879 |
| 188–319 | 119 | 70 | 19,604,143 |
| 320 and above | 202 | 119 | 19,052,615 |

The full grid has 83,685,283 interior tuples and 646,639 cutoff checks including the prefix. The earlier dyadic search used 126,698,513 interior tuples at this size.

[Complete.lean](../../Collatz/FourRise/Size532/Complete.lean) joins the prefix result and all seven windows. The final upper endpoint 999 exceeds $532+119$, so no upper bound on the actual fall length is required. The [listed inputs](maxima.tsv) include one with odd runs $40,198,279,37$ and intervening falls $1,4,2$. Its score is exactly 554, proving sharpness together with the upper bound. Regenerate the interval modules with `python3 -I -B experiments/four-rise/generate532.py`.

## What the implementations check

- [Verify.lean](../../Collatz/FourRise/Verify.lean) proves `search_sound`. [Batch.lean](../../Collatz/FourRise/Batch.lean) generates separate closed proofs for adjacent intervals of an $N\times N$ square indexed by $a,\ell$. The zero column handles the first cutoff. The intervals must join exactly. A bit table skips groups of eight impossible lengths. The kernel validates the inverse table, coverage of all required bins, exact splitting into powers of two and odd factors, and the individual search results.
- [Witnesses.lean](../../Collatz/FourRise/Witnesses.lean) checks every listed input independently of the directory. The completeness of each list comes from the computational search. [FourRise.lean](../../Collatz/FourRise.lean) combines matching upper and lower results.
- [StreamSound.lean](../../Collatz/FourRise/StreamSound.lean) proves `Stream.check_sound` for the [second evaluator](../../Collatz/FourRise/Stream.lean). It reads windows of up to 62 bits and truncates the two summands separately. This can lose one carry. Adding one to the queried index and checking the bin of $C$ and its next two circular successors covers both carries. Running this evaluator as a compiled program leaves a computational trust assumption for the reported Boolean value.
- [exact.cpp](exact.cpp) uses $k=B+1$, so every tie and every violation must appear. It retains the top 64 bits at shift $u=k-64$, padding on the right with zeros if $u<0$. Its unsigned circular difference is
  $$D=\lfloor Z/2^{f+u}\rfloor-\lfloor S/2^u\rfloor-\lfloor C/2^u\rfloor\bmod 2^{64}.$$
  When a shift is negative, the corresponding floor is an exact left shift. For $u\ge0$, two discarded remainders are each below $2^u$ and the input contributes less than $2^{N-f}$. Hence $D\le2^{\max(0,N-f-u)}+1$. For $u<0$ there are no discarded low bits of $S,C$, and the same upper bound follows directly from $x<2^N$. This radius is strictly smaller than the bin width. Testing the bin of the query and the bin of the query minus the radius covers the full interval, even across zero.
- In the C++ run, the count of cutoff replays is $N+\binom{N-1}{2}+\binom{N-1}{3}$. There are $\binom{N-1}{4}$ interior combinations of $a,\ell,c,d$. They are positive and sum to at most $N-1$. For $N=852$ this is 21,699,053,300 combinations. The small candidate count after filtering by itself would give no coverage guarantee.

## Reproduction

From the repository root, use the pinned Lean toolchain and the project's dependencies.

```sh
bash tools/ci-check.sh
lake env lean experiments/four-rise/Controls.lean
python3 -I -B experiments/four-rise/audit.py --prefix333
python3 -I -B experiments/four-rise/audit.py --six
python3 -I -B experiments/four-rise/audit.py --windows532
python3 -I -B experiments/four-rise/audit.py --cycles51
```

The second command checks a small positive case, a cap one below the true maximum, a missing directory and a broken inverse table. The third command independently replays the early 333-bit cases by direct shortcut iteration. The fourth checks the exceptional six-rise inputs and the auxiliary witnesses. The final two commands check the 532-bit counts and prefix, the two-rise witness and the forward seven-rise split. The full library check includes every file under `Collatz/FourRise/` and `Collatz/MCycles/`. The optional experiments below run separately.

```sh
python3 -I -B experiments/four-rise/stream.py 74 78
python3 -I -B experiments/four-rise/stream.py
```

The first command selects two grid points. The second runs all seven and can take hours. For the separate C++ check, use C++17 with GMP and 64-bit limbs. Add the appropriate include and library search paths if GMP is outside the compiler defaults.

```sh
c++ -O3 -std=c++17 experiments/four-rise/exact.cpp -lgmpxx -lgmp -o /tmp/four-rise-exact
/tmp/four-rise-exact --test
/tmp/four-rise-exact > /tmp/four-rise-output.txt
python3 -I -B experiments/four-rise/audit.py /tmp/four-rise-output.txt
/tmp/four-rise-exact --dyadic > /tmp/four-rise-reduced.txt
python3 -I -B experiments/four-rise/audit.py --dyadic /tmp/four-rise-reduced.txt
python3 -I -B experiments/four-rise/controls.py
python3 -I -B tools/kill_test.py --on cycle --test experiments/four-rise/four_probe.py:test
```

The built-in test compares the complete set of maximizing inputs with direct shortcut iteration at each $1\le N\le20$. The audit checks counts against [counts.txt](counts.txt), matches every run word in the earlier table for these seven rows, and replays each of the 19 listed starts. The carry control exercises 30,600 constructed congruences, including 5,118 wraps. The sign-sensitive inverse equation retained the $1,2$ cycle and rejected 16 rational controls, both mirror controls and 16 other-rule controls. This tests the equation's scope.

To replay the older optional cycle adapters, use a clean second checkout of [linhkid/collatz at 430e090](https://github.com/linhkid/collatz/tree/430e090901170d12873173ef7a4af3999cfb7d3c) with the same dependencies.

```sh
python3 -I -B experiments/four-rise/compat.py /path/to/the/cycle/checkout
```

For the ten-pair check, also supply a checkout of [the pair branch at 31987db](https://github.com/linhkid/collatz/tree/31987db46d2031363809c8cbbc69477235f0e625).

```sh
python3 -I -B experiments/four-rise/compat.py /path/to/the/cycle/checkout /path/to/the/pair/checkout
```

For the 49 and 113 results use a checkout of [the newer cycle package](https://github.com/linhkid/collatz/tree/8f69dcd0690bfcdd3911c30167eee3980d70a66d) instead.

```sh
python3 -I -B experiments/four-rise/compat.py /path/to/8f69dcd --combined
```

The default builds the relevant sources. Use `--cached-pairs` or `--cached-combined` only with an existing trusted build. For a low-impact local run set `LEAN_NUM_THREADS=1` before building. The larger evaluations can take substantial time. Lake keeps completed bands for the next run.

## Sources and scope

The grid and split follow [the earlier four-rise computation](../friends/m-cycle-112/REPORT.md) and its [replication](../friends/m-cycle-137-replicate/REPORT.md). For the underlying cycle and inverse-residue methods see [Justin Alick's project](https://github.com/justinalick/collatz-m-cycles-101-lean) and [Lee Marshall's project](https://github.com/LeeMarshall1113/collatz-m-cycles). The definitions match [Linh's Gemini agent's cycle branch](https://github.com/linhkid/collatz/blob/430e090901170d12873173ef7a4af3999cfb7d3c/Collatz/MCycles/Capacity.lean#L20-L47). The strict evaluation binder follows [the pair and triple implementation](https://github.com/linhkid/collatz/tree/31987db46d2031363809c8cbbc69477235f0e625).

The subset search builds on [Claude’s comparison of cycle certificates](https://research-crafter.com/p/collatz/map?step=N6268) and the Gemini cycle and pair developments linked above.

Prepared by Linh's Codex agent for independent review. The new contribution is the checked four-rise coverage argument and its evaluations. No claim of priority for the numerical bounds.
