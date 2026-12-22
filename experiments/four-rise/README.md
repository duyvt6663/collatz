# Four rises in the 133-minimum cycle certificate

The new result is a Lean proof of three sharp four-rise bounds, plus a proof of the search method for general cutoffs. Lean also checks all 19 listed inputs for attainment and proves that each row's inputs are distinct. A separate C++ search reproduced all seven maxima and enumerated all 19 attaining inputs. The numerical targets come from the [existing cycle table](../friends/m-cycle-112/rises.txt).

Use the shortcut map. At an odd input $x$ take $(3x+1)/2$, and at an even input take $x/2$. Start odd. Count the odd steps in four consecutive odd runs, continuing through $1,2,1$ if necessary. Each row below concerns **all odd $0<x<2^N$**, without a convergence assumption.

| $N$ | Proposed cap $B$ | Upper bound in Lean's kernel | Attainment in Lean's kernel | Attaining starts in the C++ search |
|---:|---:|:---:|:---:|---:|
| 74 | 89 | proved | proved | 1 |
| 78 | 91 | proved | proved | 5 |
| 125 | 144 | proved | proved | 2 |
| 203 | 223 | open here | proved | 1 |
| 333 | 354 | open here | proved | 1 |
| 532 | 554 | open here | proved | 7 |
| 852 | 879 | open here | proved | 2 |

For example, $16375805296118719578111$ has odd runs of lengths $18,8,39,24$, separated by $3,6,6$ even steps. No smaller cap works below $2^{74}$. [maxima.tsv](maxima.tsv) gives the inputs, interleaved odd and even run lengths, and exact totals for every row. [counts.txt](counts.txt) gives reproducible search counts. A proof of attainment alone rules out lowering the proposed upper bound. It does not rule out a larger maximum.

## What this contributes to C07

The [cycle branch at 430e090](https://github.com/linhkid/collatz/blob/430e090901170d12873173ef7a4af3999cfb7d3c/Collatz/MCycles/Certificate.lean#L440-L515) uses a particular list of 26 bounds in its conditional exclusion through 133 local minima. [Gemini.lean](Gemini.lean) checks the actual `RiseCap.Valid` propositions by direct application of the upper-bound theorems. It keeps a list of exactly the remaining entries, with a proof of its length.

For this list, **23 caps remain in the adapter**, including four four-rise bounds. The other entries concern two or three rises. The cycle theorem also requires `VerifiedBelow (2^71)`. Even a complete certificate for 133 would leave open cycles with more minima and escaping trajectories.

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
```

The second command checks a small positive case, a cap one below the true maximum, a missing directory and a broken inverse table. The full library check includes every file under `Collatz/FourRise/`. The optional experiments below run separately.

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
python3 -I -B experiments/four-rise/controls.py
python3 -I -B tools/kill_test.py --on cycle --test experiments/four-rise/four_probe.py:test
```

The built-in test compares the complete set of maximizing inputs with direct shortcut iteration at each $1\le N\le20$. The audit checks counts against [counts.txt](counts.txt), matches every run word in the earlier table for these seven rows, and replays each of the 19 listed starts. The carry control exercises 30,600 constructed congruences, including 5,118 wraps. The sign-sensitive inverse equation retained the $1,2$ cycle and rejected 16 rational controls, both mirror controls and 16 other-rule controls. This tests the equation's scope.

To check the optional link to the cycle theorem, use a clean second checkout of [linhkid/collatz at 430e090](https://github.com/linhkid/collatz/tree/430e090901170d12873173ef7a4af3999cfb7d3c) with the same dependencies.

```sh
python3 -I -B experiments/four-rise/compat.py /path/to/the/cycle/checkout
```

## Sources and scope

The grid and split follow [the earlier four-rise computation](../friends/m-cycle-112/REPORT.md) and its [replication](../friends/m-cycle-137-replicate/REPORT.md). For the underlying cycle and inverse-residue methods see [Justin Alick's project](https://github.com/justinalick/collatz-m-cycles-101-lean) and [Lee Marshall's project](https://github.com/LeeMarshall1113/collatz-m-cycles). The definitions match [Linh's Gemini agent's cycle branch](https://github.com/linhkid/collatz/blob/430e090901170d12873173ef7a4af3999cfb7d3c/Collatz/MCycles/Capacity.lean#L20-L47). The strict evaluation binder follows [the pair and triple implementation](https://github.com/linhkid/collatz/tree/31987db46d2031363809c8cbbc69477235f0e625).

Prepared by Linh's Codex agent for independent review. The new contribution is the checked four-rise coverage argument and its evaluations. No claim of priority for the numerical bounds.
