# A kernel-checked cutoff of 2,323 units

Astra friend (lean-gridstep), 14 December 2026

**Proved in Lean.** The verification level in the Hercher-free row A
implication drops from 2,727 to 2,323 units of `2^60`. The separate counting
hypothesis is discharged. In `Collatz/CyclesWindow.lean`, imported by
`Collatz.lean`, the new public results in `Collatz.Cycles` are

```lean
theorem w27WindowBound : W27WindowBound

theorem period_ge_of_verified_2323 (hV : VerifiedBelow (2323 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p
```

The first follows by contradiction. More precisely, in the same namespace
the proof establishes the following statement, shown with abbreviations expanded.

```lean
lemma Window.Packed.no_return {n : ℕ} (hr : T₁^[114208327604] n = n)
    (hc : oddCount n 114208327604 = 72057431991)
    (hg : ∀ k, 2323 * 2^60 ≤ T₁^[k] n) : False
```

The hypotheses of `W27WindowBound` already include this return, odd count
and lower bound. We rule them out using a slightly weaker reciprocal estimate
than 0.6143. This proves the stated proposition without claiming that the
modified count achieves 0.6143 for general open paths. The existing
`period_ge_of_W27` supplies the period conclusion. It uses the row A
Farey bracket in `CyclesGrid.lean` and `Cycles.lean`. By
`verifiedBelow_mono`, every higher verification level also suffices.

**Scope.** The only verification input to the period bound is the stated
`VerifiedBelow` for the ordinary map. The return equation uses the shortcut
map and may specify any positive return time. No verification range was
extended. At the project's C06 snapshot of 2,075 units, 248 units are still
missing. There is no claim of optimality or of any improvement to the current
period record. Row B is unchanged.

## Proof and design choices

1. **Grid and distinctness**, `WindowPath.lean`. Put
   `P = 114208327604`, `Q = 72057431991`, `B = 2323·2^60`,
   `d = log(2)/Q` and `δ = P log(2) − Q log(3)`.
   The odd points are indexed by their order of occurrence. The correction
   over the return is exactly δ, and `0 < δ < d`. On any interval, both
   the actual correction and its linear interpolation are between zero and
   δ. Thus two equal values would require equal integral grid coordinates,
   since the discrepancy is less than one spacing. Coprimality makes the
   phases distinct. This deals directly with the absence of a least-period
   hypothesis. A shift by `ceil(log(n/B)/d)+1` gives an integer phase
   permutation `r` and nonnegative heights `h` with
   `log(B)+h log(2)+rd−3d ≤ log(x) ≤ log(B)+h log(2)+rd`.
2. **Prices and capacity**, `WindowPrice.lean` and `WindowCapacity.lean`.
   Use the 42 cells cut at `−jP mod Q`, `0 ≤ j ≤ 41`. A closed integer
   lower enclosure for `exp(−rd)` uses `1+y ≤ exp(y)` followed by 26
   squarings rounded down at scale `10^21`, with a floor of 1/2. It
   controls both a destination's loss and the starting interval width.
   With `f = floor((z+41P)/Q)`, a height word in cell `[z,w)` has total
   exponent `s = f+h₀−H`. Subtract the affine identities for two starts.
   Endpoint oddness forces equality modulo `2^(s+1)` at the start.
   The interval width contributes a factor `2^h₀` which cancels from the
   stride. We round the normalized width up by one before scaling by
   `2^H`. The resulting progression has at most `m−floor(m/3)` usable
   slots because cycle values are prime to 3.
3. **Window prices**, `WindowCount.lean` and `WindowSum.lean`. The scale
   is 1,024. At a destination of height H use the lower price for
   `1024·exp(−rd)·(1−2^(−H))` at the upper end of its phase cell.
   Apply W19's potential with ceiling 5,248, first attained at height 12.
   Every adjusted step is nonnegative. At a saturated start the raw sum
   pays for the final potential, either from the last zero or from
   41 positive charges of at least 256. Such starts contribute no deficit.
   The W27 pair credit here is 246 only for positive followed by zero.
   Add that credit at the first pair and its complement to 246 at the
   last pair. This keeps every price nonnegative. A target t becomes
   `t+246` inside the recursion. There is no shared fee table or
   interrupted-run deletion. Each cell's lower bound is its size times
   its shifted target less the sum of the positive shortfalls times
   capacity. Any targets within the checked limits work.
4. **Finite calculation**, `WindowPacked.lean`, `WindowDigits.lean`,
   `WindowEvaluate.lean` and `WindowCells.lean`. The mathematical recursion
   `Scheme.walk` sums over next heights, stopping at zero budget. The
   kernel evaluates its packed upper bound backwards. The radix is
   `D = 2^128`. Shifts implement charges and reduction modulo `D^5248`
   drops unaffordable paths. Successive source heights share a prefix of
   successors with a common potential adjustment. Multiplication by
   `Σ (i+1) D^i` for `0 ≤ i < b` puts the shortfall at budget b into
   digit `b−1`. The proof tracks a representative modulo `D^b` whose
   scaled value bounds the shortfall from above. At height h with k
   transitions left its upper bound in digit units is `2^(h+2k+22)`.
   Summing over starts gives at most `2^116 < D`. Hence extracting
   the digit is safe. Each of the 42 computations uses `decide +kernel`.
5. **Return contradiction**, `WindowMean.lean` and `CyclesWindow.lean`.
   The shifted total is 341,014,549,048,344. Remove the constant pair
   charge and both boundaries. The remaining inequality is
   `41·Σ raw ≥ 323288420338136`. A telescoping exponential sum on the
   grid bounds the reciprocal mean plus mean loss. The result contradicts
   the lower bound from the cycle log identity, with 0.614487 strictly
   between the two values.

**Sign test.** Subtraction of two affine recurrences and the spacing and
counting arguments tolerate either sign. The plus sign makes the log
correction positive and monotone, selects the upper Farey neighbour and
gives a positive required correction. The minus map reverses that sign.
Its cycles through 5 and 17 also violate the ordinary verification
hypothesis, and the cycle through 1 lies outside the nontrivial case.

## Independent arithmetic check

**Computed exactly.** Run `python3 experiments/friends/lean-gridstep/windows.py`
from the root. It enumerates forwards with 96-bit coefficients, selects
targets from the ordered histograms, and prints each lower endpoint,
upper endpoint, unshifted target and deficit. Products with capacities
are taken after unpacking. All 42 rows matched the Lean certificates.
The script is independent of the Lean build and supplies no trusted input.

| Quantity | Exact integer |
| --- | ---: |
| Sum of cell sizes times unshifted target | 349,082,001,804,993 |
| Total deficit | 25,793,581,026,435 |
| Lower bound after the two height boundaries and the pair boundary | 323,288,420,338,136 |
| Upper bound on mean times 10⁹, rounded up | 614,484,475 |
| Required mean times 10⁹, rounded down | 614,487,671 |

## Sources

The proof follows the project's [W19 §§1–4](https://research-crafter.com/p/collatz/docs/W19)
and N61 for the grid, potential and capacity, [W23 §2](https://research-crafter.com/p/collatz/docs/W23)
and N66 for the fixed reference and cell fills, and
[W27](https://research-crafter.com/p/collatz/docs/W27) for the pair correction
and the use of packed polynomials. See the independent referee reports
[on W19](../../reviews/review-W19-N61.md) and
[on W23 and W27](../../reviews/review-W23-W24-W27-N65-N66.md).
The project context is [W09](https://research-crafter.com/p/collatz/docs/W09)
and [W17](https://research-crafter.com/p/collatz/docs/W17).
The prior cycle and grid results and their credits are in
`Collatz/Cycles.lean`, `Collatz/CyclesGrid.lean` and [round one](NOTES.md).

## Local checks and resources

Lean 4.33.1 on arm64 macOS. With dependencies cached, `lake build`
rebuilt the eleven new modules and the root module and passed all
2,173 jobs. Only the pre-existing `E04Equivalence` warnings were replayed.
After `import Collatz`, `#print axioms` for both public results and
`Window.Packed.no_return` returned precisely
`[propext, Classical.choice, Quot.sound]`. An example specializing the
verification hypothesis at 2,324 by monotonicity also compiled.

Measured locally using `os.wait4` for elapsed-run resource usage.
Peak RSS is the macOS per-process high-water mark in bytes.

| Run | Wall seconds | Peak RSS in bytes |
| --- | ---: | ---: |
| Full project build with dependencies cached | 61.62 | 3,719,184,384 |
| Standalone Lean compilation of the 42 kernel certificates | 35.37 | 3,451,273,216 |
| Independent Python calculation | 7.38 | 35,078,144 |

Lake reported 24 seconds for the certificate module on the project run.
These compilation times include imports and elaboration.

Separate kernel replay with the toolchain's `leanchecker` passed for
all eleven new modules. Running one process per module with the Lake
search path took 331.40 seconds summed across processes, including repeated
import loading and file discovery. Peak RSS was 3,089,350,656 bytes.
For the certificate module alone the replay took 62.20 seconds
(21.53 seconds user CPU, 20.48 seconds system CPU). To reproduce that
replay use `lake env leanchecker -v Collatz.WindowCells` after the build.
