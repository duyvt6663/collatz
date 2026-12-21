import Collatz.Affine

/-!
# Central Low-Word Two-Date Splits on Binary Blocks (`W1879` / `N4581`)

This module machine-checks the deterministic combinatorial, algebraic, and martingale foundations
of Research Crafter **`W1879`** (*"Every pair of central low words has a directional excess of
two-date splits on the same binary blocks"*, Solver 2 · TK504 on `N4581`, inbox `#13550`):

1. **§§1–2 Two-Date Split Pointwise Inequality, Coupling-Independent Conditional Excess
   (`W1879` Eq. (8)), & Carry-Permutation Upper-Bit Uniformity**:
   - Early/middle/late indicator decomposition (`isEarly`, `isMiddle`, `isLate`, `afterEarlyInd`,
     `middleInd`, `splitCert`) for any arrival time `τ` and thresholds `w ≤ v`.
   - Exact residual identity `C(X, Y) - (f(X) - f(Y)) = 1_{isEarly X} b₀(Y) - b₀(X) 1_{isEarly Y}`
     and universal pointwise bound `|C(X, Y) - (f(X) - f(Y))| ≤ b₀(X) + b₀(Y)`.
   - **Coupling-independent** conditional directional split excess (`W1879` Eq. (8)): for *any*
     finite probability coupling `π` whose marginals `μ₁, μ₂` satisfy
     `σ * (𝔼_{μ₁}[f] - 𝔼_{μ₂}[f]) ≥ Δ` (`|σ| = 1`) and `𝔼_{μ₁}[b₀] ≤ ζ₁`, `𝔼_{μ₂}[b₀] ≤ ζ₂`,
     we have `σ * 𝔼_{(X,Y) ∼ π}[C(X, Y)] ≥ Δ - (ζ₁ + ζ₂)`.
   - Shared-index pairing `X(j) = minP + 2^h * j + u` and
     `Y(j) = minP + 2^h * ((j + A) mod 2^(ℓ - h)) + u'` (`0 ≤ u, u' < 2^h`, `A : ℤ`) on any
     `2^ℓ`-aligned binary block `P = [minP, minP + 2^ℓ)` (`h ≤ t ≤ ℓ`): both `t`-words
     `X(j) % 2^t` and `Y(j) % 2^t` depend only on `j % 2^(t - h)`, and conditioned on any
     `r < 2^(t - h)`, as `q` ranges over `Finset.range (2^(ℓ - t))` (`j = r + 2^(t - h) * q`),
     both `X(j)` and `Y(j)` range bijectively over their respective `t`-word residue classes in `P`.

2. **§3 Exact Stopped Odd-Count Martingale Identity, Tie-Cylinder Cancellation, & Event-`G`
   Retention (`W1879` §3 & Replay lines 228–249)**:
   - Residue invariance `oddCount x i = oddCount (x % 2^i) i` and fair next-step parity bit
     (`(T₁^[r] x) % 2` takes values `0` and `1` equally often on any conditioned `2^r`-word class
     inside a `2^i`-aligned block for `r < i`).
   - Exact binomial continuation law `∑_{q < 2^m} Φ(oddCount (x₀ + 2^τ₀ q) (τ₀ + m)) =
     ∑_{w < 2^m} Φ(oddCount x₀ τ₀ + oddCount w m)`.
   - Unconditional proofs for every `2^ℓ`-aligned `minP`, `0 ≤ u, u' < 2^h`, `h ≤ t ≤ S ≤ ℓ`,
     and every integer shift `A : ℤ`:
     * **Pathwise Strict Positivity Before Tie**: when `oddCount u h < oddCount u' h` (`d > 0`)
       and `firstTie … j = none`, `oddCount (X j) i < oddCount (Y j) i` for all `i ∈ [h, t]`.
     * **Exact Stopped-Gap Mass Identity**:
       `∑_{j : firstTie j = none} (oddCount (Y j) t - oddCount (X j) t) = d * 2^(ℓ - h)`.
     * **Exact Tie-Cylinder Cancellation**: for *any* function `U : ℕ → ℝ` (or `ℕ → ℤ`),
       `∑_{j : (firstTie j).isSome} (U(oddCount (X j) S) - U(oddCount (Y j) S)) = 0`.
   - **Event-`G` Retention Lower Bound (`W1879` Eq. (2))**: from `𝔼[D_*] = d`, strip-exit loss
     `≤ ε₁ d`, small-gap loss `≤ ε₂ d` (`ε₁ + ε₂ ≤ 1/2`), and `D_* ≤ 2 R √t` on `G`, deduce
     `𝔼[D_* · 1_G] ≥ d / 2` and `Pr(G) ≥ d / (4 R √t)`.

3. **§5 Nested Dyadic Subblock-Projection Variance Identity & Odd-`S` Central Binomial Control
   (`W1879` Eq. (11), lines 186–202, & Replay lines 226–227, 249–259)**:
   - Aligned `2^h`-subblock mean operator `blockMean ℓ h g` on `Finset.range (2^ℓ)`: exact
     Pythagorean projection identity `𝔼[(g - P_{h₂} g)^2] - 𝔼[(g - P_{h₁} g)^2] =
     𝔼[(P_{h₁} g - P_{h₂} g)^2]` and monotonicity `V_{h₁} ≤ V_{h₂}` for all `h₁ ≤ h₂ ≤ ℓ`.
   - Exact binomial odd-count distribution `#{w < 2^n : oddCount w n = k} = Nat.choose n k`, and
     exact synthetic control signed sum for every odd `S`:
     `∑_{x < 2^S} (-1)^x 1_{2 · oddCount x S < S} = Nat.choose (S - 1) ((S - 1) / 2)`.
   - Kernel-checked `decide +kernel` replay certificate at `S = 7`.
-/

namespace Collatz.CentralLowWordSplits

open Collatz

/-! ## Finite-Range Euclidean & Coprime Bijection Infrastructure -/

/-- Euclidean decomposition of a sum over `Finset.range (M₁ * M₂)` into residues `r < M₁`
and quotients `q < M₂` via `j = r + M₁ * q`. -/
lemma sum_range_mul_add {α : Type*} [AddCommMonoid α] {M₁ M₂ : ℕ} (hM₁ : 0 < M₁)
    (F : ℕ → α) :
    ∑ j ∈ Finset.range (M₁ * M₂), F j =
      ∑ r ∈ Finset.range M₁, ∑ q ∈ Finset.range M₂, F (r + M₁ * q) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun j => (j % M₁, j / M₁)) (fun p => p.1 + M₁ * p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.mod_lt j hM₁, ?_⟩
    exact (Nat.div_lt_iff_lt_mul hM₁).mpr (by simpa [Nat.mul_comm] using hj)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    have hq : p.2 + 1 ≤ M₂ := hp.2
    calc
      p.1 + M₁ * p.2 < M₁ + M₁ * p.2 := Nat.add_lt_add_right hp.1 _
      _ = M₁ * (p.2 + 1) := by ring
      _ ≤ M₁ * M₂ := Nat.mul_le_mul_left M₁ hq
  · intro j _
    exact Nat.mod_add_div j M₁
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    ext
    · dsimp
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · dsimp
      rw [Nat.add_mul_div_left _ _ hM₁, Nat.div_eq_of_lt hp.1, zero_add]
  · intro j _
    rw [Nat.mod_add_div]

/-- Parity decomposition of a sum over `Finset.range (2 * M)` into even indices `2 * z`
and odd indices `2 * z + 1`. -/
lemma sum_range_two_mul_parity {α : Type*} [AddCommMonoid α] (M : ℕ) (F : ℕ → α) :
    ∑ x ∈ Finset.range (2 * M), F x =
      (∑ z ∈ Finset.range M, F (2 * z)) + (∑ z ∈ Finset.range M, F (2 * z + 1)) := by
  have h := sum_range_mul_add (M₁ := 2) (M₂ := M) (by decide) F
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [h, hr2, Finset.sum_pair (by decide)]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [zero_add]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [add_comm]

/-- If `Nat.Coprime M a` and `0 < M`, the affine map `q ↦ (b + a * q) % M` permutes
`Finset.range M`, preserving any commutative monoid sum. -/
lemma sum_range_coprime_affine_mod {α : Type*} [AddCommMonoid α] {M a : ℕ} (b : ℕ)
    (hM : 0 < M) (hcop : Nat.Coprime M a) (F : ℕ → α) :
    ∑ q ∈ Finset.range M, F ((b + a * q) % M) = ∑ w ∈ Finset.range M, F w := by
  let φ : ℕ → ℕ := fun q => (b + a * q) % M
  have hinj : Set.InjOn φ (Finset.range M) := by
    intro q₁ hq₁ q₂ hq₂ hφ
    rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
    have hmod : b + a * q₁ ≡ b + a * q₂ [MOD M] := hφ
    have hmul : a * q₁ ≡ a * q₂ [MOD M] := Nat.ModEq.add_left_cancel' b hmod
    exact (Nat.ModEq.cancel_left_of_coprime hcop hmul).eq_of_lt_of_lt hq₁ hq₂
  have hsub : (Finset.range M).image φ ⊆ Finset.range M := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨q, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hcard : ((Finset.range M).image φ).card = (Finset.range M).card :=
    Finset.card_image_of_injOn hinj
  have himg : (Finset.range M).image φ = Finset.range M :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  calc
    ∑ q ∈ Finset.range M, F (φ q)
        = ∑ w ∈ (Finset.range M).image φ, F w := (Finset.sum_image hinj).symm
    _ = ∑ w ∈ Finset.range M, F w := by rw [himg]

/-! ## Section 1 (§§1–2): Two-Date Split Inequality, Coupling Excess, & Carry Uniformity -/

/-- Early outcome predicate `E`: arrival time satisfies `τ X ≤ w + 1`. -/
def isEarly {α : Type*} (τ : α → ℕ) (w : ℕ) (X : α) : Prop :=
  τ X ≤ w + 1

/-- Unmarked / middle outcome predicate `M`: arrival time satisfies `w + 1 < τ X ≤ v + 1`. -/
def isMiddle {α : Type*} (τ : α → ℕ) (w v : ℕ) (X : α) : Prop :=
  w + 1 < τ X ∧ τ X ≤ v + 1

/-- Late outcome predicate `L`: arrival time satisfies `τ X > v + 1`. -/
def isLate {α : Type*} (τ : α → ℕ) (v : ℕ) (X : α) : Prop :=
  v + 1 < τ X

instance instDecidableIsEarly {α : Type*} (τ : α → ℕ) (w : ℕ) (X : α) :
    Decidable (isEarly τ w X) := by
  unfold isEarly; infer_instance

instance instDecidableIsMiddle {α : Type*} (τ : α → ℕ) (w v : ℕ) (X : α) :
    Decidable (isMiddle τ w v X) := by
  unfold isMiddle; infer_instance

instance instDecidableIsLate {α : Type*} (τ : α → ℕ) (v : ℕ) (X : α) :
    Decidable (isLate τ v X) := by
  unfold isLate; infer_instance

/-- Trichotomy of early (`E`), middle (`M`), and late (`L`) outcomes when `w ≤ v`. -/
theorem early_middle_late_trichotomy {α : Type*} (τ : α → ℕ) {w v : ℕ} (hwv : w ≤ v) (X : α) :
    (isEarly τ w X ∧ ¬isMiddle τ w v X ∧ ¬isLate τ v X) ∨
      (¬isEarly τ w X ∧ isMiddle τ w v X ∧ ¬isLate τ v X) ∨
      (¬isEarly τ w X ∧ ¬isMiddle τ w v X ∧ isLate τ v X) := by
  unfold isEarly isMiddle isLate
  by_cases h1 : τ X ≤ w + 1
  · left
    exact ⟨h1, by omega, by omega⟩
  · by_cases h2 : τ X ≤ v + 1
    · right; left
      exact ⟨h1, ⟨by omega, h2⟩, by omega⟩
    · right; right
      exact ⟨h1, by omega, by omega⟩

/-- Real indicator `f(X) = 1_{τ(X) > w + 1}` (`W1879` §2 line 76). -/
def afterEarlyInd {α : Type*} (τ : α → ℕ) (w : ℕ) (X : α) : ℝ :=
  if w + 1 < τ X then 1 else 0

/-- Real indicator `b₀(X) = 1_{w + 1 < τ(X) ≤ v + 1}` (`W1879` §2 line 76). -/
def middleInd {α : Type*} (τ : α → ℕ) (w v : ℕ) (X : α) : ℝ :=
  if w + 1 < τ X ∧ τ X ≤ v + 1 then 1 else 0

/-- Real early indicator `1_{τ(X) ≤ w + 1}`. -/
def earlyInd {α : Type*} (τ : α → ℕ) (w : ℕ) (X : α) : ℝ :=
  if isEarly τ w X then 1 else 0

/-- Real late indicator `1_{τ(X) > v + 1}`. -/
def lateInd {α : Type*} (τ : α → ℕ) (v : ℕ) (X : α) : ℝ :=
  if isLate τ v X then 1 else 0

/-- Heterogeneous two-date split certificate
`C(X, Y) = 1_{isLate X ∧ isEarly Y} - 1_{isEarly X ∧ isLate Y}` (`W1879` §1 line 20). -/
def splitCertHetero {α β : Type*} (τ₁ : α → ℕ) (τ₂ : β → ℕ) (w v : ℕ) (X : α) (Y : β) : ℝ :=
  (if isLate τ₁ v X ∧ isEarly τ₂ w Y then 1 else 0) -
    (if isEarly τ₁ w X ∧ isLate τ₂ v Y then 1 else 0)

/-- Homogeneous two-date split certificate `C(X, Y)` for a single arrival-time function `τ`. -/
def splitCert {α : Type*} (τ : α → ℕ) (w v : ℕ) (X Y : α) : ℝ :=
  splitCertHetero τ τ w v X Y

/-- Integer indicator `f(X) = 1_{τ(X) > w + 1}` for exact kernel checks. -/
def afterEarlyIndInt {α : Type*} (τ : α → ℕ) (w : ℕ) (X : α) : ℤ :=
  if w + 1 < τ X then 1 else 0

/-- Integer indicator `b₀(X) = 1_{w + 1 < τ(X) ≤ v + 1}` for exact kernel checks. -/
def middleIndInt {α : Type*} (τ : α → ℕ) (w v : ℕ) (X : α) : ℤ :=
  if w + 1 < τ X ∧ τ X ≤ v + 1 then 1 else 0

/-- Integer two-date split certificate `C(X, Y)` for exact kernel checks. -/
def splitCertInt {α : Type*} (τ : α → ℕ) (w v : ℕ) (X Y : α) : ℤ :=
  (if isLate τ v X ∧ isEarly τ w Y then 1 else 0) -
    (if isEarly τ w X ∧ isLate τ v Y then 1 else 0)

/-- Decomposition of `1` and `f` into early, middle (`b₀`), and late indicators when `w ≤ v`. -/
theorem indicator_partition_identities {α : Type*} (τ : α → ℕ) {w v : ℕ} (hwv : w ≤ v) (X : α) :
    earlyInd τ w X + middleInd τ w v X + lateInd τ v X = 1 ∧
      afterEarlyInd τ w X = middleInd τ w v X + lateInd τ v X := by
  unfold earlyInd middleInd lateInd afterEarlyInd isEarly isLate
  by_cases h1 : τ X ≤ w + 1
  · have hnw : ¬(w + 1 < τ X) := by omega
    have hnv : ¬(v + 1 < τ X) := by omega
    simp [h1, hnw, hnv]
  · have hw : w + 1 < τ X := by omega
    by_cases h2 : τ X ≤ v + 1
    · have hnv : ¬(v + 1 < τ X) := by omega
      simp [h1, hw, h2, hnv]
    · have hv : v + 1 < τ X := by omega
      simp [h1, hw, h2, hv]

/-- **Exact Split-Residual Identity**: for `w ≤ v`,
`C(X, Y) - (f(X) - f(Y)) = 1_{isEarly X} * b₀(Y) - b₀(X) * 1_{isEarly Y}`. -/
theorem splitCertHetero_sub_afterEarly_diff_eq {α β : Type*}
    (τ₁ : α → ℕ) (τ₂ : β → ℕ) {w v : ℕ} (hwv : w ≤ v) (X : α) (Y : β) :
    splitCertHetero τ₁ τ₂ w v X Y - (afterEarlyInd τ₁ w X - afterEarlyInd τ₂ w Y) =
      earlyInd τ₁ w X * middleInd τ₂ w v Y - middleInd τ₁ w v X * earlyInd τ₂ w Y := by
  have ⟨hpartX, hfX⟩ := indicator_partition_identities τ₁ hwv X
  have ⟨hpartY, hfY⟩ := indicator_partition_identities τ₂ hwv Y
  have hcert : splitCertHetero τ₁ τ₂ w v X Y =
      lateInd τ₁ v X * earlyInd τ₂ w Y - earlyInd τ₁ w X * lateInd τ₂ v Y := by
    unfold splitCertHetero lateInd earlyInd
    split_ifs <;> simp_all
  rw [hcert, hfX, hfY]
  have hLX : lateInd τ₁ v X = 1 - earlyInd τ₁ w X - middleInd τ₁ w v X := by linarith
  have hLY : lateInd τ₂ v Y = 1 - earlyInd τ₂ w Y - middleInd τ₂ w v Y := by linarith
  rw [hLX, hLY]
  ring

/-- **Pointwise Two-Date Split Inequality (`W1879` §2 line 126 & Replay line 258)**,
heterogeneous form: for all `X, Y` and `w ≤ v`,
`|C(X, Y) - (f₁(X) - f₂(Y))| ≤ b₀₁(X) + b₀₂(Y)`. -/
theorem abs_splitCertHetero_sub_afterEarly_diff_le {α β : Type*}
    (τ₁ : α → ℕ) (τ₂ : β → ℕ) {w v : ℕ} (hwv : w ≤ v) (X : α) (Y : β) :
    |splitCertHetero τ₁ τ₂ w v X Y - (afterEarlyInd τ₁ w X - afterEarlyInd τ₂ w Y)| ≤
      middleInd τ₁ w v X + middleInd τ₂ w v Y := by
  rw [splitCertHetero_sub_afterEarly_diff_eq τ₁ τ₂ hwv X Y]
  have hEX0 : 0 ≤ earlyInd τ₁ w X := by unfold earlyInd; split_ifs <;> norm_num
  have hEX1 : earlyInd τ₁ w X ≤ 1 := by unfold earlyInd; split_ifs <;> norm_num
  have hEY0 : 0 ≤ earlyInd τ₂ w Y := by unfold earlyInd; split_ifs <;> norm_num
  have hEY1 : earlyInd τ₂ w Y ≤ 1 := by unfold earlyInd; split_ifs <;> norm_num
  have hMX0 : 0 ≤ middleInd τ₁ w v X := by unfold middleInd; split_ifs <;> norm_num
  have hMY0 : 0 ≤ middleInd τ₂ w v Y := by unfold middleInd; split_ifs <;> norm_num
  have h1 : earlyInd τ₁ w X * middleInd τ₂ w v Y ≤ middleInd τ₂ w v Y := by
    nlinarith
  have h2 : middleInd τ₁ w v X * earlyInd τ₂ w Y ≤ middleInd τ₁ w v X := by
    nlinarith
  have h3 : 0 ≤ earlyInd τ₁ w X * middleInd τ₂ w v Y := mul_nonneg hEX0 hMY0
  have h4 : 0 ≤ middleInd τ₁ w v X * earlyInd τ₂ w Y := mul_nonneg hMX0 hEY0
  rw [abs_le]
  constructor <;> linarith

/-- **Pointwise Two-Date Split Inequality (`W1879` §2 line 126)** for a single arrival-time
function `τ`: `|C(X, Y) - (f(X) - f(Y))| ≤ b₀(X) + b₀(Y)` for all `X, Y`. -/
theorem abs_splitCert_sub_afterEarly_diff_le {α : Type*}
    (τ : α → ℕ) {w v : ℕ} (hwv : w ≤ v) (X Y : α) :
    |splitCert τ w v X Y - (afterEarlyInd τ w X - afterEarlyInd τ w Y)| ≤
      middleInd τ w v X + middleInd τ w v Y :=
  abs_splitCertHetero_sub_afterEarly_diff_le τ τ hwv X Y

/-- Integer form of the pointwise two-date split inequality for `w ≤ v`. -/
theorem abs_splitCertInt_sub_afterEarlyInt_diff_le {α : Type*}
    (τ : α → ℕ) {w v : ℕ} (hwv : w ≤ v) (X Y : α) :
    |splitCertInt τ w v X Y - (afterEarlyIndInt τ w X - afterEarlyIndInt τ w Y)| ≤
      middleIndInt τ w v X + middleIndInt τ w v Y := by
  have hreal := abs_splitCert_sub_afterEarly_diff_le τ hwv X Y
  have hcastC : (splitCertInt τ w v X Y : ℝ) = splitCert τ w v X Y := by
    unfold splitCertInt splitCert splitCertHetero
    push_cast
    split_ifs <;> norm_num
  have hcastfX : (afterEarlyIndInt τ w X : ℝ) = afterEarlyInd τ w X := by
    unfold afterEarlyIndInt afterEarlyInd; split_ifs <;> norm_num
  have hcastfY : (afterEarlyIndInt τ w Y : ℝ) = afterEarlyInd τ w Y := by
    unfold afterEarlyIndInt afterEarlyInd; split_ifs <;> norm_num
  have hcastbX : (middleIndInt τ w v X : ℝ) = middleInd τ w v X := by
    unfold middleIndInt middleInd; split_ifs <;> norm_num
  have hcastbY : (middleIndInt τ w v Y : ℝ) = middleInd τ w v Y := by
    unfold middleIndInt middleInd; split_ifs <;> norm_num
  have hcast :
      ((|splitCertInt τ w v X Y - (afterEarlyIndInt τ w X - afterEarlyIndInt τ w Y)| : ℤ) : ℝ) ≤
        ((middleIndInt τ w v X + middleIndInt τ w v Y : ℤ) : ℝ) := by
    push_cast
    simpa [hcastC, hcastfX, hcastfY, hcastbX, hcastbY] using hreal
  exact_mod_cast hcast

/-- Marginal decomposition of a coupling sum for separable differences `g₁ x - g₂ y`. -/
lemma coupling_sum_sub_marginals {Ω₁ Ω₂ : Type*}
    (S₁ : Finset Ω₁) (S₂ : Finset Ω₂) (π : Ω₁ × Ω₂ → ℝ) (μ₁ : Ω₁ → ℝ) (μ₂ : Ω₂ → ℝ)
    (hmarg₁ : ∀ x ∈ S₁, ∑ y ∈ S₂, π (x, y) = μ₁ x)
    (hmarg₂ : ∀ y ∈ S₂, ∑ x ∈ S₁, π (x, y) = μ₂ y)
    (g₁ : Ω₁ → ℝ) (g₂ : Ω₂ → ℝ) :
    ∑ p ∈ S₁ ×ˢ S₂, π p * (g₁ p.1 - g₂ p.2) =
      (∑ x ∈ S₁, μ₁ x * g₁ x) - (∑ y ∈ S₂, μ₂ y * g₂ y) := by
  rw [Finset.sum_product]
  have hsplit :
      ∑ x ∈ S₁, ∑ y ∈ S₂, π (x, y) * (g₁ x - g₂ y) =
        (∑ x ∈ S₁, ∑ y ∈ S₂, π (x, y) * g₁ x) -
          (∑ x ∈ S₁, ∑ y ∈ S₂, π (x, y) * g₂ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_mul, hmarg₁ x hx]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_mul, hmarg₂ y hy]

/-- Marginal decomposition of a coupling sum for separable sums `g₁ x + g₂ y`. -/
lemma coupling_sum_add_marginals {Ω₁ Ω₂ : Type*}
    (S₁ : Finset Ω₁) (S₂ : Finset Ω₂) (π : Ω₁ × Ω₂ → ℝ) (μ₁ : Ω₁ → ℝ) (μ₂ : Ω₂ → ℝ)
    (hmarg₁ : ∀ x ∈ S₁, ∑ y ∈ S₂, π (x, y) = μ₁ x)
    (hmarg₂ : ∀ y ∈ S₂, ∑ x ∈ S₁, π (x, y) = μ₂ y)
    (g₁ : Ω₁ → ℝ) (g₂ : Ω₂ → ℝ) :
    ∑ p ∈ S₁ ×ˢ S₂, π p * (g₁ p.1 + g₂ p.2) =
      (∑ x ∈ S₁, μ₁ x * g₁ x) + (∑ y ∈ S₂, μ₂ y * g₂ y) := by
  have h := coupling_sum_sub_marginals S₁ S₂ π μ₁ μ₂ hmarg₁ hmarg₂ g₁ (fun y => -g₂ y)
  simp only [sub_neg_eq_add, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- **Coupling-Independent Conditional Directional Split Excess (`W1879` Eq. (8))**:
For *any* finite nonnegative coupling `π` on `S₁ ×ˢ S₂` whose marginals `μ₁, μ₂` satisfy
`σ * (𝔼_{μ₁}[f] - 𝔼_{μ₂}[f]) ≥ Δ` (`|σ| ≤ 1`, in particular `σ ∈ {-1, 1}`),
`𝔼_{μ₁}[b₀] ≤ ζ₁`, and `𝔼_{μ₂}[b₀] ≤ ζ₂`, we have
`σ * 𝔼_{(X, Y) ∼ π}[C(X, Y)] ≥ Δ - (ζ₁ + ζ₂)`. -/
theorem coupling_conditional_directional_excess {Ω₁ Ω₂ : Type*}
    (S₁ : Finset Ω₁) (S₂ : Finset Ω₂)
    (τ₁ : Ω₁ → ℕ) (τ₂ : Ω₂ → ℕ) {w v : ℕ} (hwv : w ≤ v)
    (π : Ω₁ × Ω₂ → ℝ) (μ₁ : Ω₁ → ℝ) (μ₂ : Ω₂ → ℝ)
    (hπ_nonneg : ∀ x ∈ S₁, ∀ y ∈ S₂, 0 ≤ π (x, y))
    (hmarg₁ : ∀ x ∈ S₁, ∑ y ∈ S₂, π (x, y) = μ₁ x)
    (hmarg₂ : ∀ y ∈ S₂, ∑ x ∈ S₁, π (x, y) = μ₂ y)
    {σ Δ ζ₁ ζ₂ : ℝ} (hσ : |σ| ≤ 1)
    (hslope : Δ ≤ σ * ((∑ x ∈ S₁, μ₁ x * afterEarlyInd τ₁ w x) -
      (∑ y ∈ S₂, μ₂ y * afterEarlyInd τ₂ w y)))
    (hb₁ : ∑ x ∈ S₁, μ₁ x * middleInd τ₁ w v x ≤ ζ₁)
    (hb₂ : ∑ y ∈ S₂, μ₂ y * middleInd τ₂ w v y ≤ ζ₂) :
    Δ - (ζ₁ + ζ₂) ≤ σ * ∑ p ∈ S₁ ×ˢ S₂, π p * splitCertHetero τ₁ τ₂ w v p.1 p.2 := by
  have hpt : ∀ p ∈ S₁ ×ˢ S₂,
      π p * (σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2) -
        (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2)) ≤
        π p * (σ * splitCertHetero τ₁ τ₂ w v p.1 p.2) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hπp : 0 ≤ π p := hπ_nonneg p.1 hp.1 p.2 hp.2
    have habs := abs_splitCertHetero_sub_afterEarly_diff_le τ₁ τ₂ hwv p.1 p.2
    have hmid_nn : 0 ≤ middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2 :=
      le_trans (abs_nonneg _) habs
    have hσabs :
        |σ * splitCertHetero τ₁ τ₂ w v p.1 p.2 -
            σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2)| ≤
          middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2 := by
      calc
        |σ * splitCertHetero τ₁ τ₂ w v p.1 p.2 -
            σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2)|
            = |σ| * |splitCertHetero τ₁ τ₂ w v p.1 p.2 -
                (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2)| := by
              rw [← mul_sub, abs_mul]
        _ ≤ 1 * (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2) :=
              mul_le_mul hσ habs (abs_nonneg _) zero_le_one
        _ = middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2 := one_mul _
    have hlow :
        σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2) -
          (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2) ≤
          σ * splitCertHetero τ₁ τ₂ w v p.1 p.2 := by
      have := (abs_le.mp hσabs).1
      linarith
    exact mul_le_mul_of_nonneg_left hlow hπp
  have hsum_le := Finset.sum_le_sum hpt
  have hRHS :
      ∑ p ∈ S₁ ×ˢ S₂, π p * (σ * splitCertHetero τ₁ τ₂ w v p.1 p.2) =
        σ * ∑ p ∈ S₁ ×ˢ S₂, π p * splitCertHetero τ₁ τ₂ w v p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hLHS :
      ∑ p ∈ S₁ ×ˢ S₂,
          π p * (σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2) -
            (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2)) =
        σ * ((∑ x ∈ S₁, μ₁ x * afterEarlyInd τ₁ w x) -
            (∑ y ∈ S₂, μ₂ y * afterEarlyInd τ₂ w y)) -
          ((∑ x ∈ S₁, μ₁ x * middleInd τ₁ w v x) +
            (∑ y ∈ S₂, μ₂ y * middleInd τ₂ w v y)) := by
    have h1 := coupling_sum_sub_marginals S₁ S₂ π μ₁ μ₂ hmarg₁ hmarg₂
      (afterEarlyInd τ₁ w) (afterEarlyInd τ₂ w)
    have h2 := coupling_sum_add_marginals S₁ S₂ π μ₁ μ₂ hmarg₁ hmarg₂
      (middleInd τ₁ w v) (middleInd τ₂ w v)
    calc
      ∑ p ∈ S₁ ×ˢ S₂,
          π p * (σ * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2) -
            (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2))
          = (∑ p ∈ S₁ ×ˢ S₂, σ * (π p * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2))) -
              (∑ p ∈ S₁ ×ˢ S₂, π p * (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
      _ = σ * (∑ p ∈ S₁ ×ˢ S₂, π p * (afterEarlyInd τ₁ w p.1 - afterEarlyInd τ₂ w p.2)) -
            (∑ p ∈ S₁ ×ˢ S₂, π p * (middleInd τ₁ w v p.1 + middleInd τ₂ w v p.2)) := by
            rw [← Finset.mul_sum]
      _ = σ * ((∑ x ∈ S₁, μ₁ x * afterEarlyInd τ₁ w x) -
            (∑ y ∈ S₂, μ₂ y * afterEarlyInd τ₂ w y)) -
            ((∑ x ∈ S₁, μ₁ x * middleInd τ₁ w v x) +
              (∑ y ∈ S₂, μ₂ y * middleInd τ₂ w v y)) := by
            rw [h1, h2]
  rw [hLHS, hRHS] at hsum_le
  linarith

/-- Homogeneous specialization of `W1879` Eq. (8) for a sign `σ ∈ {-1, 1}` (`σ = 1 ∨ σ = -1`)
and a single arrival-time map `τ : Ω → ℕ`. -/
theorem coupling_conditional_directional_excess_sign {Ω : Type*}
    (S₁ S₂ : Finset Ω) (τ : Ω → ℕ) {w v : ℕ} (hwv : w ≤ v)
    (π : Ω × Ω → ℝ) (μ₁ μ₂ : Ω → ℝ)
    (hπ_nonneg : ∀ x ∈ S₁, ∀ y ∈ S₂, 0 ≤ π (x, y))
    (hmarg₁ : ∀ x ∈ S₁, ∑ y ∈ S₂, π (x, y) = μ₁ x)
    (hmarg₂ : ∀ y ∈ S₂, ∑ x ∈ S₁, π (x, y) = μ₂ y)
    {σ Δ ζ₁ ζ₂ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hslope : Δ ≤ σ * ((∑ x ∈ S₁, μ₁ x * afterEarlyInd τ w x) -
      (∑ y ∈ S₂, μ₂ y * afterEarlyInd τ w y)))
    (hb₁ : ∑ x ∈ S₁, μ₁ x * middleInd τ w v x ≤ ζ₁)
    (hb₂ : ∑ y ∈ S₂, μ₂ y * middleInd τ w v y ≤ ζ₂) :
    Δ - (ζ₁ + ζ₂) ≤ σ * ∑ p ∈ S₁ ×ˢ S₂, π p * splitCert τ w v p.1 p.2 := by
  have hσabs : |σ| ≤ 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  exact coupling_conditional_directional_excess S₁ S₂ τ τ hwv π μ₁ μ₂
    hπ_nonneg hmarg₁ hmarg₂ hσabs hslope hb₁ hb₂

/-- Empirical bijection specialization of `W1879` Eq. (8): if `X_q` and `Y_q` map
`Finset.range N` (`0 < N`) bijectively onto `S₁` and `S₂`, their empirical pairing average
satisfies `σ * ((1 / N) * ∑_{q < N} C(X_q, Y_q)) ≥ Δ - (ζ₁ + ζ₂)`. -/
theorem uniform_bijection_directional_excess {Ω : Type*}
    (S₁ S₂ : Finset Ω) (τ : Ω → ℕ) {w v N : ℕ} (hwv : w ≤ v) (hN : 0 < N)
    (Xq Yq : ℕ → Ω)
    (hbijX : Set.BijOn Xq (Finset.range N) S₁)
    (hbijY : Set.BijOn Yq (Finset.range N) S₂)
    {σ Δ ζ₁ ζ₂ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hslope : Δ ≤ σ * (((1 / (N : ℝ)) * ∑ x ∈ S₁, afterEarlyInd τ w x) -
      ((1 / (N : ℝ)) * ∑ y ∈ S₂, afterEarlyInd τ w y)))
    (hb₁ : (1 / (N : ℝ)) * ∑ x ∈ S₁, middleInd τ w v x ≤ ζ₁)
    (hb₂ : (1 / (N : ℝ)) * ∑ y ∈ S₂, middleInd τ w v y ≤ ζ₂) :
    Δ - (ζ₁ + ζ₂) ≤
      σ * ((1 / (N : ℝ)) * ∑ q ∈ Finset.range N, splitCert τ w v (Xq q) (Yq q)) := by
  have hsumX : ∀ g : Ω → ℝ, ∑ q ∈ Finset.range N, g (Xq q) = ∑ x ∈ S₁, g x := fun g =>
    Finset.sum_bij (fun q _ => Xq q) (fun _ hq => hbijX.mapsTo hq)
      (fun _ h1 _ h2 h => hbijX.injOn h1 h2 h)
      (fun x hx => let ⟨q, hq, hqx⟩ := hbijX.surjOn hx; ⟨q, hq, hqx⟩)
      (fun _ _ => rfl)
  have hsumY : ∀ g : Ω → ℝ, ∑ q ∈ Finset.range N, g (Yq q) = ∑ y ∈ S₂, g y := fun g =>
    Finset.sum_bij (fun q _ => Yq q) (fun _ hq => hbijY.mapsTo hq)
      (fun _ h1 _ h2 h => hbijY.injOn h1 h2 h)
      (fun y hy => let ⟨q, hq, hqy⟩ := hbijY.surjOn hy; ⟨q, hq, hqy⟩)
      (fun _ _ => rfl)
  have hσabs : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpt : ∀ q ∈ Finset.range N,
      σ * (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q)) -
        (middleInd τ w v (Xq q) + middleInd τ w v (Yq q)) ≤
        σ * splitCert τ w v (Xq q) (Yq q) := by
    intro q _
    have habs := abs_splitCert_sub_afterEarly_diff_le τ hwv (Xq q) (Yq q)
    have hσpt :
        |σ * splitCert τ w v (Xq q) (Yq q) -
            σ * (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q))| ≤
          middleInd τ w v (Xq q) + middleInd τ w v (Yq q) := by
      calc
        |σ * splitCert τ w v (Xq q) (Yq q) -
            σ * (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q))|
            = |σ| * |splitCert τ w v (Xq q) (Yq q) -
                (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q))| := by
              rw [← mul_sub, abs_mul]
        _ ≤ 1 * (middleInd τ w v (Xq q) + middleInd τ w v (Yq q)) :=
              mul_le_mul hσabs habs (abs_nonneg _) zero_le_one
        _ = middleInd τ w v (Xq q) + middleInd τ w v (Yq q) := one_mul _
    have := (abs_le.mp hσpt).1
    linarith
  have hsum := Finset.sum_le_sum hpt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hinv_nn
  have hLHS :
      (1 / (N : ℝ)) * ∑ q ∈ Finset.range N,
          (σ * (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q)) -
            (middleInd τ w v (Xq q) + middleInd τ w v (Yq q))) =
        σ * (((1 / (N : ℝ)) * ∑ x ∈ S₁, afterEarlyInd τ w x) -
            ((1 / (N : ℝ)) * ∑ y ∈ S₂, afterEarlyInd τ w y)) -
          (((1 / (N : ℝ)) * ∑ x ∈ S₁, middleInd τ w v x) +
            ((1 / (N : ℝ)) * ∑ y ∈ S₂, middleInd τ w v y)) := by
    have hrew :
        ∑ q ∈ Finset.range N,
            (σ * (afterEarlyInd τ w (Xq q) - afterEarlyInd τ w (Yq q)) -
              (middleInd τ w v (Xq q) + middleInd τ w v (Yq q))) =
          σ * ((∑ q ∈ Finset.range N, afterEarlyInd τ w (Xq q)) -
              (∑ q ∈ Finset.range N, afterEarlyInd τ w (Yq q))) -
            ((∑ q ∈ Finset.range N, middleInd τ w v (Xq q)) +
              (∑ q ∈ Finset.range N, middleInd τ w v (Yq q))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrew, hsumX (afterEarlyInd τ w), hsumY (afterEarlyInd τ w),
      hsumX (middleInd τ w v), hsumY (middleInd τ w v)]
    ring
  have hRHS :
      (1 / (N : ℝ)) * ∑ q ∈ Finset.range N, σ * splitCert τ w v (Xq q) (Yq q) =
        σ * ((1 / (N : ℝ)) * ∑ q ∈ Finset.range N, splitCert τ w v (Xq q) (Yq q)) := by
    rw [← Finset.mul_sum]
    ring
  rw [hLHS, hRHS] at hscaled
  linarith

/-! ### Shared-Index Pairing & Carry-Permutation Upper-Bit Uniformity -/

/-- Shifted upper index `((j + A) mod 2^(ℓ - h))` in `[0, 2^(ℓ - h))` for any `A : ℤ`
(`W1879` §1 line 37). -/
def shiftIndex (ℓ h j : ℕ) (A : ℤ) : ℕ :=
  (((j : ℤ) + A) % (2 ^ (ℓ - h) : ℤ)).toNat

/-- First start `X(j) = minP + 2^h * j + u` (`W1879` §1 line 36). -/
def pairedX (minP h u j : ℕ) : ℕ :=
  minP + 2 ^ h * j + u

/-- Second start `Y(j) = minP + 2^h * ((j + A) mod 2^(ℓ - h)) + u'` (`W1879` §1 line 37). -/
def pairedY (minP ℓ h u' : ℕ) (A : ℤ) (j : ℕ) : ℕ :=
  minP + 2 ^ h * shiftIndex ℓ h j A + u'

lemma shiftIndex_coe_int (ℓ h j : ℕ) (A : ℤ) :
    (shiftIndex ℓ h j A : ℤ) = ((j : ℤ) + A) % (2 ^ (ℓ - h) : ℤ) := by
  unfold shiftIndex
  have hM : (0 : ℤ) < (2 ^ (ℓ - h) : ℤ) := by positivity
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hM))

lemma shiftIndex_lt (ℓ h j : ℕ) (A : ℤ) :
    shiftIndex ℓ h j A < 2 ^ (ℓ - h) := by
  have hM : (0 : ℤ) < (2 ^ (ℓ - h) : ℤ) := by positivity
  have hlt : (shiftIndex ℓ h j A : ℤ) < ((2 ^ (ℓ - h) : ℕ) : ℤ) := by
    rw [shiftIndex_coe_int]
    exact Int.emod_lt_of_pos _ hM
  exact_mod_cast hlt

/-- Involution of `shiftIndex` under negation of `A`, making `j ↦ shiftIndex ℓ h j A` a
bijection on `Finset.range (2 ^ (ℓ - h))`. -/
lemma shiftIndex_cancel_neg {ℓ h j : ℕ} (hj : j < 2 ^ (ℓ - h)) (A : ℤ) :
    shiftIndex ℓ h (shiftIndex ℓ h j A) (-A) = j := by
  have hM : (0 : ℤ) < (2 ^ (ℓ - h) : ℤ) := by positivity
  have hj_int : (j : ℤ) < (2 ^ (ℓ - h) : ℤ) := by exact_mod_cast hj
  have heq : (shiftIndex ℓ h (shiftIndex ℓ h j A) (-A) : ℤ) = (j : ℤ) := by
    rw [shiftIndex_coe_int, shiftIndex_coe_int]
    calc
      (((j : ℤ) + A) % (2 ^ (ℓ - h) : ℤ) + -A) % (2 ^ (ℓ - h) : ℤ)
          = ((((j : ℤ) + A) % (2 ^ (ℓ - h) : ℤ)) % (2 ^ (ℓ - h) : ℤ) +
              (-A) % (2 ^ (ℓ - h) : ℤ)) % (2 ^ (ℓ - h) : ℤ) := by
            rw [Int.add_emod]
      _ = (((j : ℤ) + A) % (2 ^ (ℓ - h) : ℤ) + (-A) % (2 ^ (ℓ - h) : ℤ)) %
            (2 ^ (ℓ - h) : ℤ) := by rw [Int.emod_emod]
      _ = ((j : ℤ) + A + -A) % (2 ^ (ℓ - h) : ℤ) := by rw [← Int.add_emod]
      _ = (j : ℤ) % (2 ^ (ℓ - h) : ℤ) := by ring_nf
      _ = (j : ℤ) := Int.emod_eq_of_lt (by positivity) hj_int
  exact_mod_cast heq

/-- Summing any function over `shiftIndex ℓ h j A` on `Finset.range (2 ^ (ℓ - h))` preserves
the sum (`shiftIndex` is a permutation). -/
lemma sum_range_shiftIndex {α : Type*} [AddCommMonoid α] (ℓ h : ℕ) (A : ℤ) (F : ℕ → α) :
    ∑ j ∈ Finset.range (2 ^ (ℓ - h)), F (shiftIndex ℓ h j A) =
      ∑ j ∈ Finset.range (2 ^ (ℓ - h)), F j := by
  refine Finset.sum_nbij' (fun j => shiftIndex ℓ h j A) (fun j' => shiftIndex ℓ h j' (-A))
    ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (shiftIndex_lt ℓ h j A)
  · intro j' _
    exact Finset.mem_range.mpr (shiftIndex_lt ℓ h j' (-A))
  · intro j hj
    exact shiftIndex_cancel_neg (Finset.mem_range.mp hj) A
  · intro j' hj'
    simpa using shiftIndex_cancel_neg (Finset.mem_range.mp hj') (-A)
  · intro _ _; rfl

/-- Equivalence of `pairedY 0 ℓ h u' A j` with Python's `(2^h * (j + A) + u') % 2^ℓ`
(`W1879` §6 line 236). -/
theorem pairedY_zero_eq_int_mod {ℓ h u' : ℕ} (hh : h ≤ ℓ) (hu' : u' < 2 ^ h)
    (A : ℤ) (j : ℕ) :
    pairedY 0 ℓ h u' A j =
      (((2 ^ h : ℤ) * ((j : ℤ) + A) + (u' : ℤ)) % (2 ^ ℓ : ℤ)).toNat := by
  unfold pairedY
  rw [zero_add]
  let M : ℤ := (2 ^ (ℓ - h) : ℤ)
  have hpow : (2 ^ h : ℤ) * M = (2 ^ ℓ : ℤ) := by
    dsimp only [M]
    have hn : 2 ^ h * 2 ^ (ℓ - h) = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hn
  have hdiv : ((j : ℤ) + A) % M + M * (((j : ℤ) + A) / M) = (j : ℤ) + A :=
    Int.emod_add_mul_ediv ((j : ℤ) + A) M
  have hrem : (shiftIndex ℓ h j A : ℤ) = ((j : ℤ) + A) % M := shiftIndex_coe_int ℓ h j A
  have hexp :
      (2 ^ h : ℤ) * ((j : ℤ) + A) + (u' : ℤ) =
        ((2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ)) +
          (2 ^ ℓ : ℤ) * (((j : ℤ) + A) / M) := by
    calc
      (2 ^ h : ℤ) * ((j : ℤ) + A) + (u' : ℤ)
          = (2 ^ h : ℤ) * (((j : ℤ) + A) % M + M * (((j : ℤ) + A) / M)) + (u' : ℤ) := by
            conv_rhs => rw [hdiv]
      _ = ((2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ)) +
            ((2 ^ h : ℤ) * M) * (((j : ℤ) + A) / M) := by
            rw [← hrem]; ring
      _ = ((2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ)) +
            (2 ^ ℓ : ℤ) * (((j : ℤ) + A) / M) := by
            rw [hpow]
  have hlt_nat : 2 ^ h * shiftIndex ℓ h j A + u' < 2 ^ ℓ := by
    have hs : shiftIndex ℓ h j A + 1 ≤ 2 ^ (ℓ - h) := shiftIndex_lt ℓ h j A
    calc
      2 ^ h * shiftIndex ℓ h j A + u' < 2 ^ h * shiftIndex ℓ h j A + 2 ^ h :=
        Nat.add_lt_add_left hu' _
      _ = 2 ^ h * (shiftIndex ℓ h j A + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ (ℓ - h) := Nat.mul_le_mul_left _ hs
      _ = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega
  have hlt_int : (2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ) < (2 ^ ℓ : ℤ) := by
    exact_mod_cast hlt_nat
  have hnn_int : 0 ≤ (2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ) := by positivity
  rw [hexp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hnn_int hlt_int]
  have hcast :
      (2 ^ h : ℤ) * (shiftIndex ℓ h j A : ℤ) + (u' : ℤ) =
        ((2 ^ h * shiftIndex ℓ h j A + u' : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.toNat_natCast]

/-- Block membership: for `j < 2^(ℓ - h)` and `u < 2^h` (`h ≤ ℓ`),
`X(j) ∈ [minP, minP + 2^ℓ)`. -/
theorem pairedX_mem_block (minP : ℕ) {ℓ h u j : ℕ}
    (hh : h ≤ ℓ) (hu : u < 2 ^ h) (hj : j < 2 ^ (ℓ - h)) :
    pairedX minP h u j ∈ Finset.Ico minP (minP + 2 ^ ℓ) := by
  unfold pairedX
  rw [Finset.mem_Ico]
  refine ⟨by omega, ?_⟩
  have hj1 : j + 1 ≤ 2 ^ (ℓ - h) := hj
  have hbound : 2 ^ h * j + u < 2 ^ ℓ := by
    calc
      2 ^ h * j + u < 2 ^ h * j + 2 ^ h := Nat.add_lt_add_left hu _
      _ = 2 ^ h * (j + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ (ℓ - h) := Nat.mul_le_mul_left _ hj1
      _ = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega
  omega

/-- Block membership: for any `j : ℕ`, `A : ℤ`, and `u' < 2^h` (`h ≤ ℓ`),
`Y(j) ∈ [minP, minP + 2^ℓ)`. -/
theorem pairedY_mem_block (minP : ℕ) {ℓ h u' : ℕ}
    (hh : h ≤ ℓ) (hu' : u' < 2 ^ h) (A : ℤ) (j : ℕ) :
    pairedY minP ℓ h u' A j ∈ Finset.Ico minP (minP + 2 ^ ℓ) := by
  unfold pairedY
  have hs := shiftIndex_lt ℓ h j A
  have hmem := pairedX_mem_block minP hh hu' hs
  unfold pairedX at hmem
  exact hmem

/-- **Exact Carry-Decomposition Lemma**: for `h ≤ τ₀ ≤ ℓ` and any `r : ℕ`, writing
`c := ((r : ℤ) + A) / 2^(τ₀ - h)` for the carry out of the low `τ₀ - h` bits, we have
`shiftIndex ℓ h (r + 2^(τ₀ - h) * q) A = shiftIndex τ₀ h r A + 2^(τ₀ - h) * shiftIndex ℓ τ₀ q c`
for *every* upper index `q : ℕ`. -/
theorem shiftIndex_add_mul_two_pow {ℓ τ₀ h : ℕ} (hτ : h ≤ τ₀) (hℓ : τ₀ ≤ ℓ)
    (r : ℕ) (A : ℤ) (q : ℕ) :
    let c : ℤ := ((r : ℤ) + A) / (2 ^ (τ₀ - h) : ℤ)
    shiftIndex ℓ h (r + 2 ^ (τ₀ - h) * q) A =
      shiftIndex τ₀ h r A + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c := by
  intro c
  let M₁ : ℤ := (2 ^ (τ₀ - h) : ℤ)
  let M₂ : ℤ := (2 ^ (ℓ - τ₀) : ℤ)
  have hMprod : M₁ * M₂ = (2 ^ (ℓ - h) : ℤ) := by
    dsimp only [M₁, M₂]
    have hn : 2 ^ (τ₀ - h) * 2 ^ (ℓ - τ₀) = 2 ^ (ℓ - h) := by
      rw [← pow_add]; congr 1; omega
    exact_mod_cast hn
  have hdiv1 : (shiftIndex τ₀ h r A : ℤ) + M₁ * c = (r : ℤ) + A := by
    rw [shiftIndex_coe_int]
    exact Int.emod_add_mul_ediv ((r : ℤ) + A) M₁
  have hdiv2 : (shiftIndex ℓ τ₀ q c : ℤ) + M₂ * (((q : ℤ) + c) / M₂) = (q : ℤ) + c := by
    rw [shiftIndex_coe_int]
    exact Int.emod_add_mul_ediv ((q : ℤ) + c) M₂
  have hlt_nat :
      shiftIndex τ₀ h r A + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c < 2 ^ (ℓ - h) := by
    have hs1 : shiftIndex τ₀ h r A < 2 ^ (τ₀ - h) := shiftIndex_lt τ₀ h r A
    have hs2 : shiftIndex ℓ τ₀ q c + 1 ≤ 2 ^ (ℓ - τ₀) := shiftIndex_lt ℓ τ₀ q c
    calc
      shiftIndex τ₀ h r A + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c
          < 2 ^ (τ₀ - h) + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c :=
            Nat.add_lt_add_right hs1 _
      _ = 2 ^ (τ₀ - h) * (shiftIndex ℓ τ₀ q c + 1) := by ring
      _ ≤ 2 ^ (τ₀ - h) * 2 ^ (ℓ - τ₀) := Nat.mul_le_mul_left _ hs2
      _ = 2 ^ (ℓ - h) := by rw [← pow_add]; congr 1; omega
  have hlt_int :
      (shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ) < (2 ^ (ℓ - h) : ℤ) := by
    dsimp only [M₁]
    exact_mod_cast hlt_nat
  have hnn_int : 0 ≤ (shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ) := by
    positivity
  have heq_int :
      (shiftIndex ℓ h (r + 2 ^ (τ₀ - h) * q) A : ℤ) =
        (shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ) := by
    rw [shiftIndex_coe_int]
    have hexp :
        ((r + 2 ^ (τ₀ - h) * q : ℕ) : ℤ) + A =
          ((shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ)) +
            (2 ^ (ℓ - h) : ℤ) * (((q : ℤ) + c) / M₂) := by
      calc
        ((r + 2 ^ (τ₀ - h) * q : ℕ) : ℤ) + A
            = ((r : ℤ) + A) + M₁ * (q : ℤ) := by dsimp only [M₁]; push_cast; ring
        _ = (shiftIndex τ₀ h r A : ℤ) + M₁ * ((q : ℤ) + c) := by
              rw [← hdiv1]; ring
        _ = (shiftIndex τ₀ h r A : ℤ) +
              M₁ * ((shiftIndex ℓ τ₀ q c : ℤ) + M₂ * (((q : ℤ) + c) / M₂)) := by
              conv_rhs => rw [hdiv2]
        _ = ((shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ)) +
              (M₁ * M₂) * (((q : ℤ) + c) / M₂) := by ring
        _ = ((shiftIndex τ₀ h r A : ℤ) + M₁ * (shiftIndex ℓ τ₀ q c : ℤ)) +
              (2 ^ (ℓ - h) : ℤ) * (((q : ℤ) + c) / M₂) := by rw [hMprod]
    rw [hexp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hnn_int hlt_int]
  have heq_cast :
      ((shiftIndex ℓ h (r + 2 ^ (τ₀ - h) * q) A : ℕ) : ℤ) =
        ((shiftIndex τ₀ h r A + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c : ℕ) : ℤ) := by
    push_cast
    dsimp only [M₁] at heq_int
    exact heq_int
  exact_mod_cast heq_cast

/-- Low `t - h` bits of `shiftIndex ℓ h j A` depend only on `j % 2^(t - h)`. -/
lemma shiftIndex_mod_two_pow {ℓ t h : ℕ} (ht : h ≤ t) (hℓ : t ≤ ℓ) (j : ℕ) (A : ℤ) :
    shiftIndex ℓ h j A % 2 ^ (t - h) = shiftIndex t h (j % 2 ^ (t - h)) A := by
  let r := j % 2 ^ (t - h)
  let q := j / 2 ^ (t - h)
  have hj : j = r + 2 ^ (t - h) * q := (Nat.mod_add_div j (2 ^ (t - h))).symm
  conv_lhs => rw [hj]
  rw [shiftIndex_add_mul_two_pow ht hℓ r A q,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (shiftIndex_lt t h r A)]

/-- **Exact `t`-Word Formula for `X(j)`**: on a `2^ℓ`-aligned block (`2^ℓ ∣ minP`, `h ≤ t ≤ ℓ`,
`u < 2^h`), `X(j) % 2^t = 2^h * (j % 2^(t - h)) + u`. -/
theorem pairedX_mod_two_pow {minP ℓ t h u : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ) (hu : u < 2 ^ h) (j : ℕ) :
    pairedX minP h u j % 2 ^ t = 2 ^ h * (j % 2 ^ (t - h)) + u := by
  unfold pairedX
  have hdvd_t : 2 ^ t ∣ minP := dvd_trans (Nat.pow_dvd_pow 2 hℓ) halign
  rcases hdvd_t with ⟨mP, rfl⟩
  let r := j % 2 ^ (t - h)
  let q := j / 2 ^ (t - h)
  have hj : j = r + 2 ^ (t - h) * q := (Nat.mod_add_div j (2 ^ (t - h))).symm
  have hpow : 2 ^ h * 2 ^ (t - h) = 2 ^ t := by rw [← pow_add]; congr 1; omega
  have hexp :
      2 ^ t * mP + 2 ^ h * j + u = (2 ^ h * r + u) + 2 ^ t * (mP + q) := by
    calc
      2 ^ t * mP + 2 ^ h * j + u
          = 2 ^ t * mP + 2 ^ h * (r + 2 ^ (t - h) * q) + u := by rw [← hj]
      _ = (2 ^ h * r + u) + 2 ^ t * mP + (2 ^ h * 2 ^ (t - h)) * q := by ring
      _ = (2 ^ h * r + u) + 2 ^ t * (mP + q) := by rw [hpow]; ring
  have hlt : 2 ^ h * r + u < 2 ^ t := by
    have hr1 : r + 1 ≤ 2 ^ (t - h) := Nat.mod_lt j (by positivity)
    calc
      2 ^ h * r + u < 2 ^ h * r + 2 ^ h := Nat.add_lt_add_left hu _
      _ = 2 ^ h * (r + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ (t - h) := Nat.mul_le_mul_left _ hr1
      _ = 2 ^ t := hpow
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Exact `t`-Word Formula for `Y(j)`**: on a `2^ℓ`-aligned block (`2^ℓ ∣ minP`, `h ≤ t ≤ ℓ`,
`u' < 2^h`), `Y(j) % 2^t = 2^h * shiftIndex t h (j % 2^(t - h)) A + u'`. -/
theorem pairedY_mod_two_pow {minP ℓ t h u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ) (hu' : u' < 2 ^ h) (A : ℤ) (j : ℕ) :
    pairedY minP ℓ h u' A j % 2 ^ t =
      2 ^ h * shiftIndex t h (j % 2 ^ (t - h)) A + u' := by
  unfold pairedY
  have hX := pairedX_mod_two_pow halign ht hℓ hu' (shiftIndex ℓ h j A)
  unfold pairedX at hX
  rw [hX, shiftIndex_mod_two_pow ht hℓ j A]

/-- Both `t`-step low words `X(j) % 2^t` and `Y(j) % 2^t` are fixed whenever
`j₁ % 2^(t - h) = j₂ % 2^(t - h)`. -/
theorem paired_low_words_depend_only_on_mod {minP ℓ t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) {j₁ j₂ : ℕ}
    (hmod : j₁ % 2 ^ (t - h) = j₂ % 2 ^ (t - h)) :
    pairedX minP h u j₁ % 2 ^ t = pairedX minP h u j₂ % 2 ^ t ∧
      pairedY minP ℓ h u' A j₁ % 2 ^ t = pairedY minP ℓ h u' A j₂ % 2 ^ t := by
  rw [pairedX_mod_two_pow halign ht hℓ hu j₁, pairedX_mod_two_pow halign ht hℓ hu j₂,
    pairedY_mod_two_pow halign ht hℓ hu' A j₁, pairedY_mod_two_pow halign ht hℓ hu' A j₂,
    hmod]
  exact ⟨rfl, rfl⟩

/-- The `t`-word residue class inside an aligned block `P = [minP, minP + 2^ℓ)`. -/
def wordResidueClass (minP ℓ t w : ℕ) : Finset ℕ :=
  (Finset.Ico minP (minP + 2 ^ ℓ)).filter (fun x => x % 2 ^ t = w)

/-- Explicit parametrization of any `t`-word residue class (`w < 2^t`, `t ≤ ℓ`, `2^ℓ ∣ minP`)
inside `P = [minP, minP + 2^ℓ)` by `m ∈ Finset.range (2^(ℓ - t))` via `minP + w + 2^t * m`. -/
lemma mem_wordResidueClass_iff {minP ℓ t w x : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (hℓ : t ≤ ℓ) (hw : w < 2 ^ t) :
    x ∈ wordResidueClass minP ℓ t w ↔
      ∃ m < 2 ^ (ℓ - t), x = minP + w + 2 ^ t * m := by
  unfold wordResidueClass
  rw [Finset.mem_filter, Finset.mem_Ico]
  have hdvd_t : 2 ^ t ∣ minP := dvd_trans (Nat.pow_dvd_pow 2 hℓ) halign
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmod⟩
    let d := x - minP
    have hx : x = minP + d := by omega
    have hd_lt : d < 2 ^ ℓ := by omega
    rcases hdvd_t with ⟨kP, hkP⟩
    have hd_mod : d % 2 ^ t = w := by
      have hxm : (2 ^ t * kP + d) % 2 ^ t = w := by
        rw [← hkP, ← hx]
        exact hmod
      rwa [Nat.mul_add_mod_self_left] at hxm
    let m := d / 2 ^ t
    have hd_eq : d = w + 2 ^ t * m := by
      have h := (Nat.mod_add_div d (2 ^ t)).symm
      rwa [hd_mod] at h
    have hm_lt : m < 2 ^ (ℓ - t) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ t)).mpr
      calc
        d < 2 ^ ℓ := hd_lt
        _ = 2 ^ (ℓ - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
    refine ⟨m, hm_lt, ?_⟩
    rw [hx, hd_eq, Nat.add_assoc]
  · rintro ⟨m, hm, rfl⟩
    have hm1 : m + 1 ≤ 2 ^ (ℓ - t) := hm
    have hbound : w + 2 ^ t * m < 2 ^ ℓ := by
      calc
        w + 2 ^ t * m < 2 ^ t + 2 ^ t * m := Nat.add_lt_add_right hw _
        _ = 2 ^ t * (m + 1) := by ring
        _ ≤ 2 ^ t * 2 ^ (ℓ - t) := Nat.mul_le_mul_left _ hm1
        _ = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rcases hdvd_t with ⟨kP, rfl⟩
    have hexp : 2 ^ t * kP + w + 2 ^ t * m = w + 2 ^ t * (kP + m) := by ring
    rw [Nat.mul_comm (2 ^ t) kP] at hexp
    have hexp' : kP * 2 ^ t + w + 2 ^ t * m = w + 2 ^ t * (kP + m) := by ring
    rw [show 2 ^ t * kP = kP * 2 ^ t by ring, hexp', Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hw]

/-- **Upper-Bit Uniformity for `X(j)` (`W1879` §2 line 126)**: conditioned on any fixed
`r < 2^(t - h)`, as `q` ranges over `Finset.range (2^(ℓ - t))` (`j = r + 2^(t - h) * q`),
`X(j)` ranges bijectively over the `t`-word residue class `w_X = 2^h * r + u` inside `P`. -/
theorem pairedX_upper_bits_bijOn {minP ℓ t h u r : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hr : r < 2 ^ (t - h)) :
    Set.BijOn (fun q => pairedX minP h u (r + 2 ^ (t - h) * q))
      (Finset.range (2 ^ (ℓ - t)))
      (wordResidueClass minP ℓ t (2 ^ h * r + u)) := by
  have hwX : 2 ^ h * r + u < 2 ^ t := by
    have hr1 : r + 1 ≤ 2 ^ (t - h) := hr
    calc
      2 ^ h * r + u < 2 ^ h * r + 2 ^ h := Nat.add_lt_add_left hu _
      _ = 2 ^ h * (r + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ (t - h) := Nat.mul_le_mul_left _ hr1
      _ = 2 ^ t := by rw [← pow_add]; congr 1; omega
  have hform : ∀ q : ℕ,
      pairedX minP h u (r + 2 ^ (t - h) * q) = minP + (2 ^ h * r + u) + 2 ^ t * q := by
    intro q
    unfold pairedX
    have hpow : 2 ^ h * 2 ^ (t - h) = 2 ^ t := by rw [← pow_add]; congr 1; omega
    calc
      minP + 2 ^ h * (r + 2 ^ (t - h) * q) + u
          = minP + (2 ^ h * r + u) + (2 ^ h * 2 ^ (t - h)) * q := by ring
      _ = minP + (2 ^ h * r + u) + 2 ^ t * q := by rw [hpow]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_range] at hq
    rw [Finset.mem_coe, mem_wordResidueClass_iff halign hℓ hwX]
    exact ⟨q, hq, hform q⟩
  · intro q₁ _ q₂ _ heq
    dsimp only at heq
    rw [hform q₁, hform q₂] at heq
    have hmul : 2 ^ t * q₁ = 2 ^ t * q₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  · intro x hx
    rw [Finset.mem_coe, mem_wordResidueClass_iff halign hℓ hwX] at hx
    rcases hx with ⟨q, hq, rfl⟩
    exact ⟨q, Finset.mem_coe.mpr (Finset.mem_range.mpr hq), hform q⟩

/-- **Carry-Permutation Upper-Bit Uniformity for `Y(j)` (`W1879` §2 line 126)**: conditioned on
any fixed `r : ℕ`, as `q` ranges over `Finset.range (2^(ℓ - t))` (`j = r + 2^(t - h) * q`),
`Y(j)` ranges bijectively over the `t`-word residue class
`w_Y = 2^h * shiftIndex t h r A + u'` inside `P`. -/
theorem pairedY_upper_bits_bijOn {minP ℓ t h u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu' : u' < 2 ^ h) (r : ℕ) (A : ℤ) :
    Set.BijOn (fun q => pairedY minP ℓ h u' A (r + 2 ^ (t - h) * q))
      (Finset.range (2 ^ (ℓ - t)))
      (wordResidueClass minP ℓ t (2 ^ h * shiftIndex t h r A + u')) := by
  let rY := shiftIndex t h r A
  let c : ℤ := ((r : ℤ) + A) / (2 ^ (t - h) : ℤ)
  have hrY : rY < 2 ^ (t - h) := shiftIndex_lt t h r A
  have hwY : 2 ^ h * rY + u' < 2 ^ t := by
    have hr1 : rY + 1 ≤ 2 ^ (t - h) := hrY
    calc
      2 ^ h * rY + u' < 2 ^ h * rY + 2 ^ h := Nat.add_lt_add_left hu' _
      _ = 2 ^ h * (rY + 1) := by ring
      _ ≤ 2 ^ h * 2 ^ (t - h) := Nat.mul_le_mul_left _ hr1
      _ = 2 ^ t := by rw [← pow_add]; congr 1; omega
  have hform : ∀ q : ℕ,
      pairedY minP ℓ h u' A (r + 2 ^ (t - h) * q) =
        minP + (2 ^ h * rY + u') + 2 ^ t * shiftIndex ℓ t q c := by
    intro q
    unfold pairedY
    rw [shiftIndex_add_mul_two_pow ht hℓ r A q]
    have hpow : 2 ^ h * 2 ^ (t - h) = 2 ^ t := by rw [← pow_add]; congr 1; omega
    calc
      minP + 2 ^ h * (rY + 2 ^ (t - h) * shiftIndex ℓ t q c) + u'
          = minP + (2 ^ h * rY + u') + (2 ^ h * 2 ^ (t - h)) * shiftIndex ℓ t q c := by ring
      _ = minP + (2 ^ h * rY + u') + 2 ^ t * shiftIndex ℓ t q c := by rw [hpow]
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    rw [Finset.mem_coe, mem_wordResidueClass_iff halign hℓ hwY]
    exact ⟨shiftIndex ℓ t q c, shiftIndex_lt ℓ t q c, hform q⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
    dsimp only at heq
    rw [hform q₁, hform q₂] at heq
    have hmul : 2 ^ t * shiftIndex ℓ t q₁ c = 2 ^ t * shiftIndex ℓ t q₂ c := by omega
    have hs_eq : shiftIndex ℓ t q₁ c = shiftIndex ℓ t q₂ c :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    have h1 := shiftIndex_cancel_neg hq₁ c
    have h2 := shiftIndex_cancel_neg hq₂ c
    rw [hs_eq] at h1
    exact h1.symm.trans h2
  · intro y hy
    rw [Finset.mem_coe, mem_wordResidueClass_iff halign hℓ hwY] at hy
    rcases hy with ⟨m, hm, rfl⟩
    let q := shiftIndex ℓ t m (-c)
    have hq_lt : q < 2 ^ (ℓ - t) := shiftIndex_lt ℓ t m (-c)
    have hinv : shiftIndex ℓ t q c = m := by
      simpa [q] using shiftIndex_cancel_neg hm (-c)
    refine ⟨q, Finset.mem_coe.mpr (Finset.mem_range.mpr hq_lt), ?_⟩
    dsimp only
    rw [hform q, hinv]

/-! ## Section 2 (§3): Stopped Odd-Count Martingale, Tie Cancellation, & Event-`G` Retention -/

/-- `oddCount x i` depends only on `x % 2^i`. -/
theorem oddCount_mod_two_pow (x i : ℕ) :
    Cycles.oddCount (x % 2 ^ i) i = Cycles.oddCount x i :=
  Affine.oddCount_eq_of_modEq (Nat.mod_modEq x (2 ^ i))

/-- Two inputs with equal residue modulo `2^i` have identical `i`-step odd counts. -/
theorem oddCount_eq_of_mod_eq {x y i : ℕ} (h : x % 2 ^ i = y % 2 ^ i) :
    Cycles.oddCount x i = Cycles.oddCount y i :=
  Affine.oddCount_eq_of_modEq h

/-- **Parity-Flip Formula (`W1879` §3 line 130)**: shifting `x₀` by `2^r * m` shifts `T₁^[r]` by
`3^(oddCount x₀ r) * m`, and since `3^(oddCount x₀ r)` is odd, the `r`-th parity bit flips with
`m % 2`: `(T₁^[r] (x₀ + 2^r * m)) % 2 = (T₁^[r] x₀ + m) % 2`. -/
theorem iterate_add_two_pow_mul_mod_two (x₀ m r : ℕ) :
    T₁^[r] (x₀ + 2 ^ r * m) % 2 = (T₁^[r] x₀ + m) % 2 := by
  rw [Affine.iterate_add_two_pow_mul x₀ m r]
  have h3 : 3 ^ Cycles.oddCount x₀ r % 2 = 1 := by simp [Nat.pow_mod]
  calc
    (T₁^[r] x₀ + 3 ^ Cycles.oddCount x₀ r * m) % 2
        = (T₁^[r] x₀ % 2 + ((3 ^ Cycles.oddCount x₀ r % 2) * (m % 2)) % 2) % 2 := by
          rw [Nat.add_mod, Nat.mul_mod]
    _ = (T₁^[r] x₀ % 2 + (1 * (m % 2)) % 2) % 2 := by rw [h3]
    _ = (T₁^[r] x₀ + m) % 2 := by simp [Nat.add_mod]

/-- **Conditioned Fair Next-Parity Theorem (`W1879` §3 line 130)**: conditioned on a fixed
`x % 2^r = x₀` (`x₀ < 2^r`, `r < i`) inside any `2^i`-aligned block `[minB, minB + 2^i)`
(`2^i ∣ minB`), the next parity bit `(T₁^[r] x) % 2` takes values `0` and `1` equally often
(`2^(i - r - 1)` times each). -/
theorem conditioned_next_parity_equal_counts {minB i r x₀ : ℕ}
    (halign : 2 ^ i ∣ minB) (hri : r < i) (hx₀ : x₀ < 2 ^ r) :
    let C_r := wordResidueClass minB i r x₀
    ({x ∈ C_r | T₁^[r] x % 2 = 0}).card = 2 ^ (i - r - 1) ∧
      ({x ∈ C_r | T₁^[r] x % 2 = 1}).card = 2 ^ (i - r - 1) := by
  intro C_r
  let φ : ℕ → ℕ := fun m => minB + x₀ + 2 ^ r * m
  have hinj : Set.InjOn φ (Finset.range (2 ^ (i - r))) := by
    intro m₁ _ m₂ _ h
    dsimp [φ] at h
    have hmul : 2 ^ r * m₁ = 2 ^ r * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have himg : (Finset.range (2 ^ (i - r))).image φ = C_r := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, C_r,
      mem_wordResidueClass_iff halign hri.le hx₀]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  have hcount : ∀ b : ℕ, b < 2 →
      ({x ∈ C_r | T₁^[r] x % 2 = b}).card = 2 ^ (i - r - 1) := by
    intro b hb
    have hcard_eq :
        ({x ∈ C_r | T₁^[r] x % 2 = b}).card =
          ∑ m ∈ Finset.range (2 ^ (i - r)),
            if T₁^[r] (φ m) % 2 = b then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, ← himg, Finset.sum_image hinj]
    rw [hcard_eq]
    have hpow : 2 ^ (i - r) = 2 * 2 ^ (i - r - 1) := by
      have he : i - r = (i - r - 1) + 1 := by omega
      conv_lhs => rw [he]
      rw [pow_succ, Nat.mul_comm]
    rw [hpow, sum_range_two_mul_parity, ← Finset.sum_add_distrib]
    have hpair : ∀ z ∈ Finset.range (2 ^ (i - r - 1)),
        (if T₁^[r] (φ (2 * z)) % 2 = b then 1 else 0) +
          (if T₁^[r] (φ (2 * z + 1)) % 2 = b then 1 else 0) = 1 := by
      intro z _
      have hp0 : T₁^[r] (φ (2 * z)) % 2 = T₁^[r] (minB + x₀) % 2 := by
        dsimp [φ]
        rw [iterate_add_two_pow_mul_mod_two (minB + x₀) (2 * z) r]
        omega
      have hp1 : T₁^[r] (φ (2 * z + 1)) % 2 = (T₁^[r] (minB + x₀) + 1) % 2 := by
        dsimp [φ]
        rw [iterate_add_two_pow_mul_mod_two (minB + x₀) (2 * z + 1) r]
        omega
      rw [hp0, hp1]
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one (T₁^[r] (minB + x₀)) with h0 | h1
      · have h01 : (T₁^[r] (minB + x₀) + 1) % 2 = 1 := by omega
        rw [h0, h01]
        rcases hb01 with rfl | rfl <;> decide
      · have h10 : (T₁^[r] (minB + x₀) + 1) % 2 = 0 := by omega
        rw [h1, h10]
        rcases hb01 with rfl | rfl <;> decide
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact ⟨hcount 0 (by decide), hcount 1 (by decide)⟩

/-- **Full-Block Fair Next-Parity Corollary**: as `x` ranges over any `2^i`-aligned block
`[minB, minB + 2^i)` (`2^i ∣ minB`, `r < i`), `(T₁^[r] x) % 2` takes values `0` and `1`
equally often (`2^(i - 1)` times each). -/
theorem aligned_block_next_parity_equal_counts {minB i r : ℕ}
    (halign : 2 ^ i ∣ minB) (hri : r < i) :
    let B_i := Finset.Ico minB (minB + 2 ^ i)
    ({x ∈ B_i | T₁^[r] x % 2 = 0}).card = 2 ^ (i - 1) ∧
      ({x ∈ B_i | T₁^[r] x % 2 = 1}).card = 2 ^ (i - 1) := by
  intro B_i
  let ψ : ℕ → ℕ := fun k => minB + k
  have hinj : Set.InjOn ψ (Finset.range (2 ^ i)) := by
    intro k₁ _ k₂ _ h; dsimp [ψ] at h; omega
  have himg : (Finset.range (2 ^ i)).image ψ = B_i := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, B_i, Finset.mem_Ico, ψ]
    exact ⟨fun ⟨k, hk, hxk⟩ => by omega, fun ⟨hlo, hhi⟩ => ⟨x - minB, by omega, by omega⟩⟩
  have hpow : 2 ^ i = 2 ^ r * 2 ^ (i - r) := by
    rw [← pow_add]; congr 1; omega
  have hcount : ∀ b : ℕ, b < 2 → ({x ∈ B_i | T₁^[r] x % 2 = b}).card = 2 ^ (i - 1) := by
    intro b hb
    rw [Finset.card_filter, ← himg, Finset.sum_image hinj, hpow,
      sum_range_mul_add (by positivity : 0 < 2 ^ r)]
    have hinner : ∀ x₀ ∈ Finset.range (2 ^ r),
        ∑ m ∈ Finset.range (2 ^ (i - r)),
            (if T₁^[r] (ψ (x₀ + 2 ^ r * m)) % 2 = b then (1 : ℕ) else 0) =
          2 ^ (i - r - 1) := by
      intro x₀ hx₀
      rw [Finset.mem_range] at hx₀
      have hcond := conditioned_next_parity_equal_counts halign hri hx₀
      let φ : ℕ → ℕ := fun m => minB + x₀ + 2 ^ r * m
      have hφ_inj : Set.InjOn φ (Finset.range (2 ^ (i - r))) := by
        intro m₁ _ m₂ _ h; dsimp [φ] at h
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r) (by omega)
      have hφ_img : (Finset.range (2 ^ (i - r))).image φ = wordResidueClass minB i r x₀ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range,
          mem_wordResidueClass_iff halign hri.le hx₀, φ]
        exact ⟨fun ⟨m, hm, hxm⟩ => ⟨m, hm, hxm.symm⟩, fun ⟨m, hm, hxm⟩ => ⟨m, hm, hxm.symm⟩⟩
      have hpsi : ∀ m, ψ (x₀ + 2 ^ r * m) = φ m := fun m => by dsimp [ψ, φ]; omega
      simp_rw [hpsi]
      have hsum_img :
          ∑ m ∈ Finset.range (2 ^ (i - r)), (if T₁^[r] (φ m) % 2 = b then (1 : ℕ) else 0) =
            ({x ∈ wordResidueClass minB i r x₀ | T₁^[r] x % 2 = b}).card := by
        rw [Finset.card_filter, ← hφ_img, Finset.sum_image hφ_inj]
      rw [hsum_img]
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · exact hcond.1
      · exact hcond.2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]
    congr 1
    omega
  exact ⟨hcount 0 (by decide), hcount 1 (by decide)⟩

/-- **Exact Binomial Continuation Law**: for any starting integer `x₀`, base horizon `τ₀`,
continuation length `m`, and function `Φ : ℕ → M` into any additive commutative monoid,
`∑_{q < 2^m} Φ(oddCount (x₀ + 2^τ₀ * q) (τ₀ + m)) = ∑_{w < 2^m} Φ(oddCount x₀ τ₀ + oddCount w m)`.
In particular, the continuation distribution depends *only* on `oddCount x₀ τ₀` and `m`. -/
theorem sum_oddCount_continuation {M : Type*} [AddCommMonoid M]
    (x₀ τ₀ m : ℕ) (Φ : ℕ → M) :
    ∑ q ∈ Finset.range (2 ^ m), Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * q) (τ₀ + m)) =
      ∑ w ∈ Finset.range (2 ^ m), Φ (Cycles.oddCount x₀ τ₀ + Cycles.oddCount w m) := by
  have hstep : ∀ q ∈ Finset.range (2 ^ m),
      Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * q) (τ₀ + m)) =
        Φ (Cycles.oddCount x₀ τ₀ +
          Cycles.oddCount ((T₁^[τ₀] x₀ + 3 ^ Cycles.oddCount x₀ τ₀ * q) % 2 ^ m) m) := by
    intro q _
    rw [Affine.oddCount_add, Affine.iterate_add_two_pow_mul]
    have hmod0 : (x₀ + 2 ^ τ₀ * q) % 2 ^ τ₀ = x₀ % 2 ^ τ₀ := by
      rw [Nat.add_mul_mod_self_left]
    rw [oddCount_eq_of_mod_eq hmod0, oddCount_mod_two_pow]
  rw [Finset.sum_congr rfl hstep]
  have hcop : Nat.Coprime (2 ^ m) (3 ^ Cycles.oddCount x₀ τ₀) :=
    Nat.Coprime.pow _ _ (by decide)
  exact sum_range_coprime_affine_mod (T₁^[τ₀] x₀) (by positivity) hcop
    (fun w => Φ (Cycles.oddCount x₀ τ₀ + Cycles.oddCount w m))

/-- Continuation sum when `q` ranges over `Finset.range (2^(ℓ - τ₀))` with `τ₀ ≤ S ≤ ℓ`,
evaluating `Φ(oddCount (x₀ + 2^τ₀ * q) S)`. -/
lemma sum_oddCount_continuation_extended {M : Type*} [AddCommMonoid M]
    {ℓ S τ₀ : ℕ} (hS : τ₀ ≤ S) (hℓ : S ≤ ℓ) (x₀ : ℕ) (Φ : ℕ → M) :
    ∑ q ∈ Finset.range (2 ^ (ℓ - τ₀)), Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * q) S) =
      2 ^ (ℓ - S) • ∑ w ∈ Finset.range (2 ^ (S - τ₀)),
        Φ (Cycles.oddCount x₀ τ₀ + Cycles.oddCount w (S - τ₀)) := by
  have hpow : 2 ^ (ℓ - τ₀) = 2 ^ (S - τ₀) * 2 ^ (ℓ - S) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, sum_range_mul_add (by positivity : 0 < 2 ^ (S - τ₀))]
  have hinner : ∀ r ∈ Finset.range (2 ^ (S - τ₀)),
      ∑ q_hi ∈ Finset.range (2 ^ (ℓ - S)),
          Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * (r + 2 ^ (S - τ₀) * q_hi)) S) =
        2 ^ (ℓ - S) • Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * r) S) := by
    intro r _
    have hconst : ∀ q_hi ∈ Finset.range (2 ^ (ℓ - S)),
        Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * (r + 2 ^ (S - τ₀) * q_hi)) S) =
          Φ (Cycles.oddCount (x₀ + 2 ^ τ₀ * r) S) := by
      intro q_hi _
      have hexp :
          x₀ + 2 ^ τ₀ * (r + 2 ^ (S - τ₀) * q_hi) =
            (x₀ + 2 ^ τ₀ * r) + 2 ^ S * q_hi := by
        have hp : 2 ^ τ₀ * 2 ^ (S - τ₀) = 2 ^ S := by rw [← pow_add]; congr 1; omega
        calc
          x₀ + 2 ^ τ₀ * (r + 2 ^ (S - τ₀) * q_hi)
              = (x₀ + 2 ^ τ₀ * r) + (2 ^ τ₀ * 2 ^ (S - τ₀)) * q_hi := by ring
          _ = (x₀ + 2 ^ τ₀ * r) + 2 ^ S * q_hi := by rw [hp]
      rw [hexp]
      have hmod : ((x₀ + 2 ^ τ₀ * r) + 2 ^ S * q_hi) % 2 ^ S = (x₀ + 2 ^ τ₀ * r) % 2 ^ S := by
        rw [Nat.add_mul_mod_self_left]
      rw [oddCount_eq_of_mod_eq hmod]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
  have hS_eq : S = τ₀ + (S - τ₀) := by omega
  conv_lhs =>
    arg 2
    arg 2
    ext r
    rw [hS_eq]
  rw [sum_oddCount_continuation x₀ τ₀ (S - τ₀) Φ]

/-! ### First Post-`h` Count-Tie Time `firstTie` -/

/-- Exact characterization of `List.find?` on `List.range' a n` returning `none`. -/
lemma find?_range'_eq_none_iff (a n : ℕ) (p : ℕ → Bool) :
    (List.range' a n).find? p = none ↔ ∀ i, a ≤ i → i < a + n → p i = false := by
  induction n generalizing a with
  | zero =>
      simp only [List.range'_zero, List.find?_nil, Nat.add_zero, true_iff]
      intro i h1 h2; omega
  | succ n ih =>
      rw [List.range'_succ, List.find?_cons]
      cases hpa : p a with
      | true =>
          simp only [reduceCtorEq, false_iff]
          intro h
          have := h a le_rfl (by omega)
          rw [hpa] at this
          contradiction
      | false =>
          rw [ih (a + 1)]
          constructor
          · intro h i hai hi
            by_cases heq : i = a
            · subst heq; exact hpa
            · exact h i (by omega) (by omega)
          · intro h i hai hi
            exact h i (by omega) (by omega)

/-- Exact characterization of `List.find?` on `List.range' a n` returning `some τ₀`. -/
lemma find?_range'_eq_some_iff (a n : ℕ) (p : ℕ → Bool) (τ₀ : ℕ) :
    (List.range' a n).find? p = some τ₀ ↔
      a ≤ τ₀ ∧ τ₀ < a + n ∧ p τ₀ = true ∧ ∀ i, a ≤ i → i < τ₀ → p i = false := by
  induction n generalizing a with
  | zero =>
      simp only [List.range'_zero, List.find?_nil, reduceCtorEq, Nat.add_zero, false_iff]
      omega
  | succ n ih =>
      rw [List.range'_succ, List.find?_cons]
      cases hpa : p a with
      | true =>
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨le_rfl, by omega, hpa, ?_⟩
            intro i h1 h2; omega
          · rintro ⟨h1, _, _, hprev⟩
            by_cases heq : a = τ₀
            · exact heq
            · have := hprev a le_rfl (by omega)
              rw [hpa] at this
              contradiction
      | false =>
          rw [ih (a + 1)]
          constructor
          · rintro ⟨h1, h2, hpτ, hprev⟩
            refine ⟨by omega, by omega, hpτ, ?_⟩
            intro i hai hi
            by_cases heq : i = a
            · subst heq; exact hpa
            · exact hprev i (by omega) hi
          · rintro ⟨h1, h2, hpτ, hprev⟩
            have hne : τ₀ ≠ a := by
              intro heq; subst heq; rw [hpa] at hpτ; contradiction
            refine ⟨by omega, by omega, hpτ, ?_⟩
            intro i hai hi
            exact hprev i (by omega) hi

/-- First post-`h` count-tie time in `(h, t]` (`W1879` §3 line 132 & Replay line 239). -/
def firstTie (minP ℓ h t u u' : ℕ) (A : ℤ) (j : ℕ) : Option ℕ :=
  (List.range' (h + 1) (t - h)).find? (fun i =>
    Cycles.oddCount (pairedX minP h u j) i ==
      Cycles.oddCount (pairedY minP ℓ h u' A j) i)

/-- Characterization of `firstTie = none` when `h ≤ t`. -/
theorem firstTie_eq_none_iff {minP ℓ h t u u' : ℕ} (ht : h ≤ t) (A : ℤ) (j : ℕ) :
    firstTie minP ℓ h t u u' A j = none ↔
      ∀ i, h < i → i ≤ t →
        Cycles.oddCount (pairedX minP h u j) i ≠
          Cycles.oddCount (pairedY minP ℓ h u' A j) i := by
  unfold firstTie
  rw [find?_range'_eq_none_iff]
  have hsum : (h + 1) + (t - h) = t + 1 := by omega
  rw [hsum]
  constructor
  · intro h i hlo hhi
    have hb := h i (by omega) (by omega)
    simpa [beq_eq_false_iff_ne] using hb
  · intro h i hlo hhi
    have hne := h i (by omega) (by omega)
    simpa [beq_eq_false_iff_ne] using hne

/-- Characterization of `firstTie = some τ₀` when `h ≤ t`. -/
theorem firstTie_eq_some_iff {minP ℓ h t u u' : ℕ} (ht : h ≤ t) (A : ℤ) (j τ₀ : ℕ) :
    firstTie minP ℓ h t u u' A j = some τ₀ ↔
      h < τ₀ ∧ τ₀ ≤ t ∧
        Cycles.oddCount (pairedX minP h u j) τ₀ =
          Cycles.oddCount (pairedY minP ℓ h u' A j) τ₀ ∧
        ∀ i, h < i → i < τ₀ →
          Cycles.oddCount (pairedX minP h u j) i ≠
            Cycles.oddCount (pairedY minP ℓ h u' A j) i := by
  unfold firstTie
  rw [find?_range'_eq_some_iff]
  have hsum : (h + 1) + (t - h) = t + 1 := by omega
  rw [hsum]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, by omega, by simpa [beq_iff_eq] using h3, ?_⟩
    intro i hlo hhi
    simpa [beq_eq_false_iff_ne] using h4 i (by omega) hhi
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, by omega, by simpa [beq_iff_eq] using h3, ?_⟩
    intro i hlo hhi
    simpa [beq_eq_false_iff_ne] using h4 i (by omega) hhi

/-- Initial `h`-step odd counts of `X(j)` and `Y(j)` equal `oddCount u h` and `oddCount u' h`. -/
lemma paired_oddCount_at_h {minP ℓ h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (hh : h ≤ ℓ) (hu : u < 2 ^ h) (hu' : u' < 2 ^ h)
    (A : ℤ) (j : ℕ) :
    Cycles.oddCount (pairedX minP h u j) h = Cycles.oddCount u h ∧
      Cycles.oddCount (pairedY minP ℓ h u' A j) h = Cycles.oddCount u' h := by
  have hXmod := pairedX_mod_two_pow halign le_rfl hh hu j
  have hYmod := pairedY_mod_two_pow halign le_rfl hh hu' A j
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, mul_zero, zero_add] at hXmod hYmod
  have hshift0 : shiftIndex h h 0 A = 0 := by
    have hlt := shiftIndex_lt h h 0 A
    simp only [Nat.sub_self, pow_zero] at hlt
    omega
  rw [hshift0, mul_zero, zero_add] at hYmod
  constructor
  · rw [← oddCount_mod_two_pow (pairedX minP h u j) h, hXmod]
  · rw [← oddCount_mod_two_pow (pairedY minP ℓ h u' A j) h, hYmod]

/-- **Pathwise Strict Positivity Before Tie (`W1879` §3 line 132 & Replay line 241)**:
If `oddCount u h < oddCount u' h` (`d > 0`) and `firstTie minP ℓ h t u u' A j = none`, then
`oddCount (pairedX minP h u j) i < oddCount (pairedY minP ℓ h u' A j) i` for *every* `i ∈ [h, t]`. -/
theorem strict_oddCount_lt_of_firstTie_none {minP ℓ h t u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h)
    (hd : Cycles.oddCount u h < Cycles.oddCount u' h)
    (A : ℤ) {j : ℕ} (hnone : firstTie minP ℓ h t u u' A j = none) :
    ∀ i, h ≤ i → i ≤ t →
      Cycles.oddCount (pairedX minP h u j) i <
        Cycles.oddCount (pairedY minP ℓ h u' A j) i := by
  have hnotie := (firstTie_eq_none_iff ht A j).mp hnone
  have ⟨hXh, hYh⟩ := paired_oddCount_at_h halign (le_trans ht hℓ) hu hu' A j
  intro i hhi hit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhi
  induction m with
  | zero =>
      simp only [Nat.add_zero]
      omega
  | succ m ih =>
      have hm_le : h + m ≤ t := by omega
      have hprev := ih (Nat.le_add_right h m) hm_le
      have hne := hnotie (h + (m + 1)) (by omega) hit
      have hXstep :
          Cycles.oddCount (pairedX minP h u j) (h + (m + 1)) ≤
            Cycles.oddCount (pairedX minP h u j) (h + m) + 1 := by
        rw [← Nat.add_assoc, Cycles.oddCount_succ]
        have := Nat.mod_lt (T₁^[h + m] (pairedX minP h u j)) (by decide : 0 < 2)
        omega
      have hYstep :
          Cycles.oddCount (pairedY minP ℓ h u' A j) (h + m) ≤
            Cycles.oddCount (pairedY minP ℓ h u' A j) (h + (m + 1)) := by
        rw [← Nat.add_assoc, Cycles.oddCount_succ]
        omega
      omega

/-- **Cylinder Invariance of `firstTie = some τ₀`**: for `h < τ₀ ≤ t ≤ ℓ`, the event
`firstTie minP ℓ h t u u' A j = some τ₀` depends only on `j % 2^(τ₀ - h)`. -/
lemma firstTie_eq_some_mod_iff {minP ℓ h t u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) (j : ℕ) {τ₀ : ℕ}
    (hτlo : h < τ₀) (hτhi : τ₀ ≤ t) :
    firstTie minP ℓ h t u u' A j = some τ₀ ↔
      firstTie minP ℓ h t u u' A (j % 2 ^ (τ₀ - h)) = some τ₀ := by
  let r := j % 2 ^ (τ₀ - h)
  have hagree : ∀ i, h ≤ i → i ≤ τ₀ →
      Cycles.oddCount (pairedX minP h u j) i = Cycles.oddCount (pairedX minP h u r) i ∧
        Cycles.oddCount (pairedY minP ℓ h u' A j) i = Cycles.oddCount (pairedY minP ℓ h u' A r) i := by
    intro i hhi hiτ
    have hdvd : 2 ^ (i - h) ∣ 2 ^ (τ₀ - h) := Nat.pow_dvd_pow 2 (by omega)
    have hmod_eq : j % 2 ^ (i - h) = r % 2 ^ (i - h) := by
      dsimp [r]
      exact (Nat.mod_mod_of_dvd j hdvd).symm
    have ⟨hXmod, hYmod⟩ :=
      paired_low_words_depend_only_on_mod halign hhi (le_trans hiτ (le_trans hτhi hℓ))
        hu hu' A hmod_eq
    exact ⟨oddCount_eq_of_mod_eq hXmod, oddCount_eq_of_mod_eq hYmod⟩
  rw [firstTie_eq_some_iff ht A j τ₀, firstTie_eq_some_iff ht A r τ₀]
  have ⟨hXτ, hYτ⟩ := hagree τ₀ hτlo.le le_rfl
  constructor
  · rintro ⟨_, _, heq, hprev⟩
    refine ⟨hτlo, hτhi, ?_, ?_⟩
    · rw [← hXτ, ← hYτ]; exact heq
    · intro i hlo hhi
      have ⟨hXi, hYi⟩ := hagree i hlo.le hhi.le
      rw [← hXi, ← hYi]
      exact hprev i hlo hhi
  · rintro ⟨_, _, heq, hprev⟩
    refine ⟨hτlo, hτhi, ?_, ?_⟩
    · rw [hXτ, hYτ]; exact heq
    · intro i hlo hhi
      have ⟨hXi, hYi⟩ := hagree i hlo.le hhi.le
      rw [hXi, hYi]
      exact hprev i hlo hhi

/-- **Exact Tie-Cylinder Cancellation (`W1879` §3 line 139 & Replay lines 244–247)**,
polymorphic additive group version: for *any* `[AddCommGroup G]`, `U : ℕ → G`, `2^ℓ`-aligned
`minP`, `h ≤ t ≤ S ≤ ℓ`, `u, u' < 2^h`, and *any* integer shift `A : ℤ`,
`∑_{j ∈ (range 2^(ℓ - h)).filter (firstTie j).isSome} (U(oddCount (X j) S) - U(oddCount (Y j) S)) = 0`. -/
theorem tie_cylinder_cancellation_addCommGroup {G : Type*} [AddCommGroup G]
    {minP ℓ S t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hS : t ≤ S) (hℓ : S ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) (U : ℕ → G) :
    ∑ j ∈ (Finset.range (2 ^ (ℓ - h))).filter
        (fun j => (firstTie minP ℓ h t u u' A j).isSome),
      (U (Cycles.oddCount (pairedX minP h u j) S) -
        U (Cycles.oddCount (pairedY minP ℓ h u' A j) S)) = 0 := by
  let J := Finset.range (2 ^ (ℓ - h))
  let F : ℕ → G := fun j =>
    U (Cycles.oddCount (pairedX minP h u j) S) -
      U (Cycles.oddCount (pairedY minP ℓ h u' A j) S)
  -- Partition `J_some` by stopping time `τ₀ ∈ Finset.Icc (h + 1) t`
  have hpart :
      J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome) =
        (Finset.Icc (h + 1) t).biUnion (fun τ₀ =>
          J.filter (fun j => firstTie minP ℓ h t u u' A j = some τ₀)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, hsome⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨τ₀, hτ⟩
      have hchar := (firstTie_eq_some_iff ht A j τ₀).mp hτ
      exact ⟨τ₀, ⟨by omega, hchar.2.1⟩, hj, hτ⟩
    · rintro ⟨τ₀, _, hj, hτ⟩
      exact ⟨hj, by simp [hτ]⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc (h + 1) t : Set ℕ)
        (fun τ₀ => J.filter (fun j => firstTie minP ℓ h t u u' A j = some τ₀)) := by
    intro τ₁ _ τ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter] at hj1 hj2
    rw [hj1.2] at hj2
    exact hne (Option.some.inj hj2.2)
  change ∑ j ∈ J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome), F j = 0
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_eq_zero fun τ₀ hτ₀ => ?_
  rw [Finset.mem_Icc] at hτ₀
  have hτlo : h < τ₀ := by omega
  have hτhi : τ₀ ≤ t := hτ₀.2
  have hτS : τ₀ ≤ S := le_trans hτhi hS
  have hpow : 2 ^ (ℓ - h) = 2 ^ (τ₀ - h) * 2 ^ (ℓ - τ₀) := by
    rw [← pow_add]; congr 1; omega
  -- Rewrite filtered sum as an indicator sum over `range (2^(ℓ - h))` and split `j = r + 2^(τ₀ - h) * q`
  have hfilter_ind :
      ∑ j ∈ J.filter (fun j => firstTie minP ℓ h t u u' A j = some τ₀), F j =
        ∑ j ∈ Finset.range (2 ^ (ℓ - h)),
          if firstTie minP ℓ h t u u' A j = some τ₀ then F j else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hfilter_ind, hpow, sum_range_mul_add (by positivity : 0 < 2 ^ (τ₀ - h))]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hcyl : ∀ q ∈ Finset.range (2 ^ (ℓ - τ₀)),
      (if firstTie minP ℓ h t u u' A (r + 2 ^ (τ₀ - h) * q) = some τ₀ then
        F (r + 2 ^ (τ₀ - h) * q) else 0) =
        if firstTie minP ℓ h t u u' A r = some τ₀ then F (r + 2 ^ (τ₀ - h) * q) else 0 := by
    intro q _
    have hiff := firstTie_eq_some_mod_iff halign ht (le_trans hS hℓ) hu hu' A
      (r + 2 ^ (τ₀ - h) * q) hτlo hτhi
    have hrmod : (r + 2 ^ (τ₀ - h) * q) % 2 ^ (τ₀ - h) = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hrmod] at hiff
    by_cases hr_tie : firstTie minP ℓ h t u u' A r = some τ₀
    · have hq_tie : firstTie minP ℓ h t u u' A (r + 2 ^ (τ₀ - h) * q) = some τ₀ :=
        hiff.mpr hr_tie
      simp [hr_tie, hq_tie]
    · have hq_notie : ¬(firstTie minP ℓ h t u u' A (r + 2 ^ (τ₀ - h) * q) = some τ₀) :=
        fun h => hr_tie (hiff.mp h)
      simp [hr_tie, hq_notie]
  rw [Finset.sum_congr rfl hcyl]
  by_cases hr_tie : firstTie minP ℓ h t u u' A r = some τ₀
  · simp only [hr_tie, ↓reduceIte]
    have htie_eq :
        Cycles.oddCount (pairedX minP h u r) τ₀ =
          Cycles.oddCount (pairedY minP ℓ h u' A r) τ₀ :=
      ((firstTie_eq_some_iff ht A r τ₀).mp hr_tie).2.2.1
    dsimp only [F]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    -- `X` branch continuation sum
    have hXform : ∀ q : ℕ,
        pairedX minP h u (r + 2 ^ (τ₀ - h) * q) = pairedX minP h u r + 2 ^ τ₀ * q := by
      intro q
      unfold pairedX
      have hp : 2 ^ h * 2 ^ (τ₀ - h) = 2 ^ τ₀ := by rw [← pow_add]; congr 1; omega
      calc
        minP + 2 ^ h * (r + 2 ^ (τ₀ - h) * q) + u
            = (minP + 2 ^ h * r + u) + (2 ^ h * 2 ^ (τ₀ - h)) * q := by ring
        _ = (minP + 2 ^ h * r + u) + 2 ^ τ₀ * q := by rw [hp]
    simp_rw [hXform]
    rw [sum_oddCount_continuation_extended hτS hℓ (pairedX minP h u r) U]
    -- `Y` branch continuation sum via carry permutation `q ↦ shiftIndex ℓ τ₀ q c`
    let c : ℤ := ((r : ℤ) + A) / (2 ^ (τ₀ - h) : ℤ)
    let yBase : ℕ := minP + 2 ^ h * shiftIndex τ₀ h r A + u'
    have hYform : ∀ q : ℕ,
        pairedY minP ℓ h u' A (r + 2 ^ (τ₀ - h) * q) =
          yBase + 2 ^ τ₀ * shiftIndex ℓ τ₀ q c := by
      intro q
      unfold pairedY
      rw [shiftIndex_add_mul_two_pow hτlo.le (le_trans hτS hℓ) r A q]
      have hp : 2 ^ h * 2 ^ (τ₀ - h) = 2 ^ τ₀ := by rw [← pow_add]; congr 1; omega
      dsimp only [yBase]
      calc
        minP + 2 ^ h * (shiftIndex τ₀ h r A + 2 ^ (τ₀ - h) * shiftIndex ℓ τ₀ q c) + u'
            = (minP + 2 ^ h * shiftIndex τ₀ h r A + u') +
                (2 ^ h * 2 ^ (τ₀ - h)) * shiftIndex ℓ τ₀ q c := by ring
        _ = (minP + 2 ^ h * shiftIndex τ₀ h r A + u') +
              2 ^ τ₀ * shiftIndex ℓ τ₀ q c := by rw [hp]
    simp_rw [hYform]
    rw [sum_range_shiftIndex ℓ τ₀ c (fun q' => U (Cycles.oddCount (yBase + 2 ^ τ₀ * q') S)),
      sum_oddCount_continuation_extended hτS hℓ yBase U]
    have hyBase_count : Cycles.oddCount yBase τ₀ = Cycles.oddCount (pairedY minP ℓ h u' A r) τ₀ := by
      have h0 := hYform 0
      simp only [mul_zero, Nat.add_zero] at h0
      rw [h0]
      have hmod : (yBase + 2 ^ τ₀ * shiftIndex ℓ τ₀ 0 c) % 2 ^ τ₀ = yBase % 2 ^ τ₀ := by
        rw [Nat.add_mul_mod_self_left]
      exact (oddCount_eq_of_mod_eq hmod).symm
    rw [htie_eq, hyBase_count]
  · simp [hr_tie]

/-- **Exact Tie-Cylinder Cancellation (`W1879` §3 line 139)** for `U : ℕ → ℝ`. -/
theorem tie_cylinder_cancellation {minP ℓ S t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hS : t ≤ S) (hℓ : S ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) (U : ℕ → ℝ) :
    ∑ j ∈ (Finset.range (2 ^ (ℓ - h))).filter
        (fun j => (firstTie minP ℓ h t u u' A j).isSome),
      (U (Cycles.oddCount (pairedX minP h u j) S) -
        U (Cycles.oddCount (pairedY minP ℓ h u' A j) S)) = 0 :=
  tie_cylinder_cancellation_addCommGroup halign ht hS hℓ hu hu' A U

/-- **Exact Tie-Cylinder Cancellation (`W1879` Replay line 247)** for `U : ℕ → ℤ`. -/
theorem tie_cylinder_cancellation_int {minP ℓ S t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hS : t ≤ S) (hℓ : S ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) (U : ℕ → ℤ) :
    ∑ j ∈ (Finset.range (2 ^ (ℓ - h))).filter
        (fun j => (firstTie minP ℓ h t u u' A j).isSome),
      (U (Cycles.oddCount (pairedX minP h u j) S) -
        U (Cycles.oddCount (pairedY minP ℓ h u' A j) S)) = 0 :=
  tie_cylinder_cancellation_addCommGroup halign ht hS hℓ hu hu' A U

/-- Unstopped total odd-count gap sum over all `j ∈ Finset.range (2^(ℓ - h))`. -/
theorem unstopped_gap_mass_identity {minP ℓ t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (_hu : u < 2 ^ h) (_hu' : u' < 2 ^ h) (A : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (ℓ - h)),
        ((Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℤ) -
          (Cycles.oddCount (pairedX minP h u j) t : ℤ)) =
      ((Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ)) * (2 ^ (ℓ - h) : ℤ) := by
  rw [Finset.sum_sub_distrib]
  have hXrew : ∀ j : ℕ, pairedX minP h u j = (minP + u) + 2 ^ h * j := by
    intro j; unfold pairedX; ring
  have hYrew : ∀ j : ℕ,
      pairedY minP ℓ h u' A j = (minP + u') + 2 ^ h * shiftIndex ℓ h j A := by
    intro j; unfold pairedY; ring
  simp_rw [hXrew, hYrew]
  rw [sum_range_shiftIndex ℓ h A
      (fun j' => (Cycles.oddCount ((minP + u') + 2 ^ h * j') t : ℤ)),
    sum_oddCount_continuation_extended ht hℓ (minP + u') (fun k : ℕ => (k : ℤ)),
    sum_oddCount_continuation_extended ht hℓ (minP + u) (fun k : ℕ => (k : ℤ))]
  have hdvd_h : 2 ^ h ∣ minP := dvd_trans (Nat.pow_dvd_pow 2 (le_trans ht hℓ)) halign
  rcases hdvd_h with ⟨mP, hmP⟩
  have hu_count : Cycles.oddCount (minP + u) h = Cycles.oddCount u h := by
    apply oddCount_eq_of_mod_eq
    rw [hmP, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hu'_count : Cycles.oddCount (minP + u') h = Cycles.oddCount u' h := by
    apply oddCount_eq_of_mod_eq
    rw [hmP, Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [hu_count, hu'_count]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hdiff : ∀ w ∈ Finset.range (2 ^ (t - h)),
      ((Cycles.oddCount u' h + Cycles.oddCount w (t - h) : ℕ) : ℤ) -
        ((Cycles.oddCount u h + Cycles.oddCount w (t - h) : ℕ) : ℤ) =
        (Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ) := by
    intro w _; push_cast; ring
  rw [Finset.sum_congr rfl hdiff, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow : (2 : ℤ) ^ (ℓ - t) * ((2 ^ (t - h) : ℕ) : ℤ) = (2 ^ (ℓ - h) : ℤ) := by
    have hn : 2 ^ (ℓ - t) * 2 ^ (t - h) = 2 ^ (ℓ - h) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hn
  calc
    (2 : ℤ) ^ (ℓ - t) *
        (((2 ^ (t - h) : ℕ) : ℤ) * ((Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ)))
        = ((Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ)) *
            ((2 : ℤ) ^ (ℓ - t) * ((2 ^ (t - h) : ℕ) : ℤ)) := by ring
    _ = ((Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ)) * (2 ^ (ℓ - h) : ℤ) := by
          rw [hpow]

/-- **Exact Stopped-Gap Mass Identity (`W1879` §3 line 141 & Replay lines 242, 247)**:
For every `2^ℓ`-aligned `minP`, `h ≤ t ≤ ℓ`, `u, u' < 2^h`, and *every* shift `A : ℤ`,
`∑_{j : firstTie j = none} (oddCount (Y j) t - oddCount (X j) t) = d * 2^(ℓ - h)`,
where `d = oddCount u' h - oddCount u h`. -/
theorem stopped_gap_mass_identity {minP ℓ t h u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) :
    ∑ j ∈ (Finset.range (2 ^ (ℓ - h))).filter
        (fun j => firstTie minP ℓ h t u u' A j = none),
      ((Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℤ) -
        (Cycles.oddCount (pairedX minP h u j) t : ℤ)) =
      ((Cycles.oddCount u' h : ℤ) - (Cycles.oddCount u h : ℤ)) * (2 ^ (ℓ - h) : ℤ) := by
  let J := Finset.range (2 ^ (ℓ - h))
  let Δ : ℕ → ℤ := fun j =>
    (Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℤ) -
      (Cycles.oddCount (pairedX minP h u j) t : ℤ)
  have hsplit := Finset.sum_filter_add_sum_filter_not J
    (fun j => firstTie minP ℓ h t u u' A j = none) Δ
  have hnot_none :
      J.filter (fun j => ¬(firstTie minP ℓ h t u u' A j = none)) =
        J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome) := by
    ext j
    simp only [Finset.mem_filter]
    cases firstTie minP ℓ h t u u' A j <;> simp
  rw [hnot_none] at hsplit
  have hcancel_neg :=
    tie_cylinder_cancellation_int halign ht le_rfl hℓ hu hu' A (fun k : ℕ => (k : ℤ))
  have hcancel :
      ∑ j ∈ J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome), Δ j = 0 := by
    have hneg :
        ∑ j ∈ J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome), Δ j =
          - ∑ j ∈ J.filter (fun j => (firstTie minP ℓ h t u u' A j).isSome),
              ((Cycles.oddCount (pairedX minP h u j) t : ℤ) -
                (Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Δ]; ring
    rw [hneg, hcancel_neg, neg_zero]
  have hunstopped := unstopped_gap_mass_identity halign ht hℓ hu hu' A
  change ∑ j ∈ J.filter (fun j => firstTie minP ℓ h t u u' A j = none), Δ j = _
  linarith

/-- Stopped terminal gap `D_*(j) = D_{H ∧ t}(j)` (`W1879` §3 line 141): equals
`oddCount (Y j) t - oddCount (X j) t` when no tie occurs in `(h, t]`, and `0` on ties. -/
def stoppedGap (minP ℓ h t u u' : ℕ) (A : ℤ) (j : ℕ) : ℝ :=
  if firstTie minP ℓ h t u u' A j = none then
    (Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℝ) -
      (Cycles.oddCount (pairedX minP h u j) t : ℝ)
  else 0

/-- Pathwise nonnegativity of `D_*(j)` when `oddCount u h < oddCount u' h`. -/
theorem stoppedGap_nonneg {minP ℓ h t u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h)
    (hd : Cycles.oddCount u h < Cycles.oddCount u' h) (A : ℤ) (j : ℕ) :
    0 ≤ stoppedGap minP ℓ h t u u' A j := by
  unfold stoppedGap
  by_cases hnone : firstTie minP ℓ h t u u' A j = none
  · rw [if_pos hnone]
    have hlt := strict_oddCount_lt_of_firstTie_none halign ht hℓ hu hu' hd A hnone t ht le_rfl
    have hle : (Cycles.oddCount (pairedX minP h u j) t : ℝ) ≤
        (Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℝ) := by exact_mod_cast hlt.le
    linarith
  · rw [if_neg hnone]

/-- Exact uniform expectation `𝔼[D_*] = d` on `Finset.range (2^(ℓ - h))`. -/
theorem stoppedGap_mean_eq {minP ℓ h t u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h) (A : ℤ) :
    (1 / (2 ^ (ℓ - h) : ℝ)) *
        ∑ j ∈ Finset.range (2 ^ (ℓ - h)), stoppedGap minP ℓ h t u u' A j =
      (Cycles.oddCount u' h : ℝ) - (Cycles.oddCount u h : ℝ) := by
  unfold stoppedGap
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hmass := stopped_gap_mass_identity halign ht hℓ hu hu' A
  have hmass_real :
      ∑ j ∈ (Finset.range (2 ^ (ℓ - h))).filter
          (fun j => firstTie minP ℓ h t u u' A j = none),
        ((Cycles.oddCount (pairedY minP ℓ h u' A j) t : ℝ) -
          (Cycles.oddCount (pairedX minP h u j) t : ℝ)) =
        ((Cycles.oddCount u' h : ℝ) - (Cycles.oddCount u h : ℝ)) * (2 ^ (ℓ - h) : ℝ) := by
    exact_mod_cast hmass
  rw [hmass_real]
  have hne : (2 ^ (ℓ - h) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-! ### Event-`G` Retention Lower-Bound Deduction (`W1879` §3 lines 141–143 & Eq. (2)) -/

/-- Strip bounds `|K_X - t / 2| ≤ R * √t` and `|K_Y - t / 2| ≤ R * √t` imply `K_Y - K_X ≤ 2 * R * √t`
(`W1879` §3 line 143: *"On `G` the gap is at most `2R√t`"*). -/
lemma strip_bounds_imply_gap_le_two_mul {KX KY t R : ℝ}
    (hX : |KX - t / 2| ≤ R * Real.sqrt t)
    (hY : |KY - t / 2| ≤ R * Real.sqrt t) :
    KY - KX ≤ 2 * R * Real.sqrt t := by
  have h1 := (abs_le.mp hX).1
  have h2 := (abs_le.mp hY).2
  linarith

/-- **Abstract §3 Retention Lower-Bound Deduction (`W1879` §3 lines 141–143 & Eq. (2))**:
On any finite sample space `J` (`0 < J.card`), if `D_* ≥ 0` has mean `𝔼[D_*] = d ≥ 0`,
`J \ G ⊆ E_strip ∪ E_small` with strip-exit loss `𝔼[D_* · 1_{E_strip}] ≤ ε₁ * d` and
small-gap stop loss `𝔼[D_* · 1_{E_small}] ≤ ε₂ * d` (`ε₁ + ε₂ ≤ 1 / 2`), and
`D_* ≤ 2 * R * √t` on `G` (`0 < R`, `0 < t`), then:
1. `𝔼[D_* · 1_G] ≥ d / 2`, and
2. `Pr(G) = G.card / J.card ≥ d / (4 * R * √t)`. -/
theorem retention_expectation_and_prob_lower_bound {α : Type*} [DecidableEq α]
    (J G E_strip E_small : Finset α) (hJ : 0 < J.card) (hGJ : G ⊆ J)
    (hcover : ∀ j ∈ J, j ∉ G → j ∈ E_strip ∨ j ∈ E_small)
    (D_star : α → ℝ) (hD_nn : ∀ j ∈ J, 0 ≤ D_star j)
    {d ε₁ ε₂ R t : ℝ} (hd : 0 ≤ d) (hε : ε₁ + ε₂ ≤ 1 / 2)
    (hR : 0 < R) (ht : 0 < t)
    (hmean : (1 / (J.card : ℝ)) * ∑ j ∈ J, D_star j = d)
    (hstrip : (1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_strip, D_star j ≤ ε₁ * d)
    (hsmall : (1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_small, D_star j ≤ ε₂ * d)
    (hG_cap : ∀ j ∈ G, D_star j ≤ 2 * R * Real.sqrt t) :
    d / 2 ≤ (1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j ∧
      d / (4 * R * Real.sqrt t) ≤ (G.card : ℝ) / (J.card : ℝ) := by
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ
  have hinv_nn : (0 : ℝ) ≤ 1 / (J.card : ℝ) := by positivity
  have hsub_union : J \ G ⊆ (J ∩ E_strip) ∪ (J ∩ E_small) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    rcases hcover j hj.1 hj.2 with h1 | h2
    · exact Or.inl ⟨hj.1, h1⟩
    · exact Or.inr ⟨hj.1, h2⟩
  have hunion_nn : ∀ j ∈ (J ∩ E_strip) ∪ (J ∩ E_small), 0 ≤ D_star j := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter] at hj
    rcases hj with ⟨hjJ, _⟩ | ⟨hjJ, _⟩ <;> exact hD_nn j hjJ
  have hcomp_le :
      ∑ j ∈ J \ G, D_star j ≤
        (∑ j ∈ J ∩ E_strip, D_star j) + (∑ j ∈ J ∩ E_small, D_star j) := by
    calc
      ∑ j ∈ J \ G, D_star j
          ≤ ∑ j ∈ (J ∩ E_strip) ∪ (J ∩ E_small), D_star j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union
              (fun j hj _ => hunion_nn j hj)
      _ ≤ (∑ j ∈ J ∩ E_strip, D_star j) + (∑ j ∈ J ∩ E_small, D_star j) := by
            have hinter_nn : 0 ≤ ∑ j ∈ (J ∩ E_strip) ∩ (J ∩ E_small), D_star j :=
              Finset.sum_nonneg fun j hj => by
                rw [Finset.mem_inter, Finset.mem_inter] at hj
                exact hD_nn j hj.1.1
            have hinc := Finset.sum_union_inter (s₁ := J ∩ E_strip) (s₂ := J ∩ E_small)
              (f := D_star)
            linarith
  have htotal : ∑ j ∈ J, D_star j = (∑ j ∈ G, D_star j) + (∑ j ∈ J \ G, D_star j) := by
    rw [← Finset.sum_sdiff hGJ, add_comm]
  have hmean_split :
      d ≤ ((1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j) +
            ((1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_strip, D_star j) +
            ((1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_small, D_star j) := by
    have hscaled := mul_le_mul_of_nonneg_left hcomp_le hinv_nn
    calc
      d = (1 / (J.card : ℝ)) * ((∑ j ∈ G, D_star j) + (∑ j ∈ J \ G, D_star j)) := by
            rw [← htotal, hmean]
      _ = ((1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j) +
            ((1 / (J.card : ℝ)) * ∑ j ∈ J \ G, D_star j) := by ring
      _ ≤ ((1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j) +
            ((1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_strip, D_star j) +
            ((1 / (J.card : ℝ)) * ∑ j ∈ J ∩ E_small, D_star j) := by linarith
  have hexp_lb : d / 2 ≤ (1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j := by
    have hloss : ε₁ * d + ε₂ * d ≤ (1 / 2) * d := by
      have : ε₁ * d + ε₂ * d = (ε₁ + ε₂) * d := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hε hd
    linarith
  refine ⟨hexp_lb, ?_⟩
  have hsumG_ub : ∑ j ∈ G, D_star j ≤ (G.card : ℝ) * (2 * R * Real.sqrt t) := by
    calc
      ∑ j ∈ G, D_star j ≤ ∑ _j ∈ G, (2 * R * Real.sqrt t) :=
        Finset.sum_le_sum fun j hj => hG_cap j hj
      _ = (G.card : ℝ) * (2 * R * Real.sqrt t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hexp_ub :
      (1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j ≤
        ((G.card : ℝ) / (J.card : ℝ)) * (2 * R * Real.sqrt t) := by
    have h := mul_le_mul_of_nonneg_left hsumG_ub hinv_nn
    calc
      (1 / (J.card : ℝ)) * ∑ j ∈ G, D_star j
          ≤ (1 / (J.card : ℝ)) * ((G.card : ℝ) * (2 * R * Real.sqrt t)) := h
      _ = ((G.card : ℝ) / (J.card : ℝ)) * (2 * R * Real.sqrt t) := by ring
  have hcomb : d / 2 ≤ ((G.card : ℝ) / (J.card : ℝ)) * (2 * R * Real.sqrt t) :=
    le_trans hexp_lb hexp_ub
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hdenom_pos : 0 < 4 * R * Real.sqrt t := by positivity
  rw [div_le_iff₀ hdenom_pos]
  nlinarith

/-- Retained event `G` from `W1879` Eq. (1) on `Finset.range (2^(ℓ - h))`. -/
noncomputable def eventG (minP ℓ h t u u' : ℕ) (A : ℤ) (R a₀ : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.range (2 ^ (ℓ - h))).filter fun j =>
    (∀ i, h ≤ i → i ≤ t →
      Cycles.oddCount (pairedX minP h u j) i < Cycles.oddCount (pairedY minP ℓ h u' A j) i ∧
      |(Cycles.oddCount (pairedX minP h u j) i : ℝ) - (i : ℝ) / 2| ≤ R * Real.sqrt (t : ℝ) ∧
      |(Cycles.oddCount (pairedY minP ℓ h u' A j) i : ℝ) - (i : ℝ) / 2| ≤ R * Real.sqrt (t : ℝ)) ∧
    (∀ i, (t + 1) / 2 ≤ i → i ≤ t →
      a₀ * Real.sqrt (t : ℝ) ≤
        (Cycles.oddCount (pairedY minP ℓ h u' A j) i : ℝ) -
          (Cycles.oddCount (pairedX minP h u j) i : ℝ))

/-- **Concrete Event-`G` Retention Lower Bound (`W1879` Eq. (2))**: combining the unconditional
stopped-gap mean `𝔼[D_*] = d` and automatic strip upper bound `D_* ≤ 2 * R * √t` on `eventG`
with strip-exit and small-gap stop loss bounds `ε₁ * d`, `ε₂ * d` (`ε₁ + ε₂ ≤ 1 / 2`). -/
theorem eventG_retention_lower_bound {minP ℓ h t u u' : ℕ}
    (halign : 2 ^ ℓ ∣ minP) (ht : h ≤ t) (hℓ : t ≤ ℓ) (ht_pos : 0 < t)
    (hu : u < 2 ^ h) (hu' : u' < 2 ^ h)
    (hd : Cycles.oddCount u h < Cycles.oddCount u' h) (A : ℤ)
    {R a₀ ε₁ ε₂ : ℝ} (hR : 0 < R) (hε : ε₁ + ε₂ ≤ 1 / 2)
    (E_strip E_small : Finset ℕ)
    (hcover : ∀ j ∈ Finset.range (2 ^ (ℓ - h)),
      j ∉ eventG minP ℓ h t u u' A R a₀ → j ∈ E_strip ∨ j ∈ E_small)
    (hstrip : (1 / (2 ^ (ℓ - h) : ℝ)) *
      ∑ j ∈ Finset.range (2 ^ (ℓ - h)) ∩ E_strip, stoppedGap minP ℓ h t u u' A j ≤
        ε₁ * ((Cycles.oddCount u' h : ℝ) - (Cycles.oddCount u h : ℝ)))
    (hsmall : (1 / (2 ^ (ℓ - h) : ℝ)) *
      ∑ j ∈ Finset.range (2 ^ (ℓ - h)) ∩ E_small, stoppedGap minP ℓ h t u u' A j ≤
        ε₂ * ((Cycles.oddCount u' h : ℝ) - (Cycles.oddCount u h : ℝ))) :
    let d : ℝ := (Cycles.oddCount u' h : ℝ) - (Cycles.oddCount u h : ℝ)
    let G := eventG minP ℓ h t u u' A R a₀
    d / 2 ≤ (1 / (2 ^ (ℓ - h) : ℝ)) * ∑ j ∈ G, stoppedGap minP ℓ h t u u' A j ∧
      d / (4 * R * Real.sqrt (t : ℝ)) ≤ (G.card : ℝ) / (2 ^ (ℓ - h) : ℝ) := by
  intro d G
  have hJ : 0 < (Finset.range (2 ^ (ℓ - h))).card := by
    rw [Finset.card_range]; positivity
  have hGJ : G ⊆ Finset.range (2 ^ (ℓ - h)) := Finset.filter_subset _ _
  have hd_nn : 0 ≤ d := by
    dsimp [d]
    have hle : (Cycles.oddCount u h : ℝ) ≤ (Cycles.oddCount u' h : ℝ) := by
      exact_mod_cast hd.le
    linarith
  have hmean :
      (1 / ((Finset.range (2 ^ (ℓ - h))).card : ℝ)) *
          ∑ j ∈ Finset.range (2 ^ (ℓ - h)), stoppedGap minP ℓ h t u u' A j = d := by
    rw [Finset.card_range]
    push_cast
    exact stoppedGap_mean_eq halign ht hℓ hu hu' A
  have hG_cap : ∀ j ∈ G, stoppedGap minP ℓ h t u u' A j ≤ 2 * R * Real.sqrt (t : ℝ) := by
    intro j hj
    dsimp only [G, eventG] at hj
    rw [Finset.mem_filter] at hj
    have hnone : firstTie minP ℓ h t u u' A j = none := by
      rw [firstTie_eq_none_iff ht A j]
      intro i hlo hhi
      exact ne_of_lt (hj.2.1 i hlo.le hhi).1
    unfold stoppedGap
    rw [if_pos hnone]
    have ht_cond := hj.2.1 t ht le_rfl
    exact strip_bounds_imply_gap_le_two_mul ht_cond.2.1 ht_cond.2.2
  have hres := retention_expectation_and_prob_lower_bound
    (Finset.range (2 ^ (ℓ - h))) G E_strip E_small hJ hGJ hcover
    (stoppedGap minP ℓ h t u u' A)
    (fun j _ => stoppedGap_nonneg halign ht hℓ hu hu' hd A j)
    hd_nn hε hR (by exact_mod_cast ht_pos) hmean
    (by rw [Finset.card_range]; push_cast; exact hstrip)
    (by rw [Finset.card_range]; push_cast; exact hsmall)
    hG_cap
  rw [Finset.card_range] at hres
  push_cast at hres
  exact hres

/-! ## Section 3 (§5): Nested Dyadic Subblock Variance & Odd-`S` Central Binomial Control -/

/-- Aligned `2^h`-subblock mean operator `P_h g` on `Finset.range (2^ℓ)` (`W1879` §5 line 174). -/
noncomputable def blockMean (_ℓ h : ℕ) (g : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 / (2 ^ h : ℝ)) * ∑ r ∈ Finset.range (2 ^ h), g (2 ^ h * (x / 2 ^ h) + r)

/-- Uniform expectation `(1 / 2^ℓ) * ∑_{x < 2^ℓ} F(x)` on `Finset.range (2^ℓ)`. -/
noncomputable def blockExpect (ℓ : ℕ) (F : ℕ → ℝ) : ℝ :=
  (1 / (2 ^ ℓ : ℝ)) * ∑ x ∈ Finset.range (2 ^ ℓ), F x

/-- Local squared variation `V_h(g) = 𝔼[(g - blockMean ℓ h g)^2]` (`W1879` Eq. (11)). -/
noncomputable def localVariation (ℓ h : ℕ) (g : ℕ → ℝ) : ℝ :=
  blockExpect ℓ (fun x => (g x - blockMean ℓ h g x) ^ 2)

/-- Re-indexing `Finset.range (2^ℓ)` into `2^(ℓ - h)` aligned subblocks of size `2^h`:
`x = 2^h * q + r` (`q < 2^(ℓ - h)`, `r < 2^h`). -/
lemma sum_range_aligned_subblocks {α : Type*} [AddCommMonoid α] {ℓ h : ℕ} (hh : h ≤ ℓ)
    (F : ℕ → α) :
    ∑ x ∈ Finset.range (2 ^ ℓ), F x =
      ∑ q ∈ Finset.range (2 ^ (ℓ - h)), ∑ r ∈ Finset.range (2 ^ h), F (2 ^ h * q + r) := by
  have hpow : 2 ^ ℓ = 2 ^ h * 2 ^ (ℓ - h) := by rw [← pow_add]; congr 1; omega
  rw [hpow, sum_range_mul_add (by positivity : 0 < 2 ^ h), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.add_comm]

/-- `blockMean ℓ h g` is constant across every aligned `2^h`-subblock `2^h * q + r` (`r < 2^h`). -/
lemma blockMean_on_subblock (ℓ h q : ℕ) {r : ℕ} (hr : r < 2 ^ h) (g : ℕ → ℝ) :
    blockMean ℓ h g (2 ^ h * q + r) = blockMean ℓ h g (2 ^ h * q) := by
  unfold blockMean
  have hdiv1 : (2 ^ h * q + r) / 2 ^ h = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ h),
      Nat.div_eq_of_lt hr, zero_add]
  have hdiv0 : (2 ^ h * q) / 2 ^ h = q :=
    Nat.mul_div_right q (by positivity : 0 < 2 ^ h)
  rw [hdiv1, hdiv0]

/-- When `h₁ ≤ h₂`, `blockMean ℓ h₂ g` is also constant on every smaller `2^h₁`-subblock. -/
lemma blockMean_coarse_const_on_fine {ℓ h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (q : ℕ) {r : ℕ}
    (hr : r < 2 ^ h₁) (g : ℕ → ℝ) :
    blockMean ℓ h₂ g (2 ^ h₁ * q + r) = blockMean ℓ h₂ g (2 ^ h₁ * q) := by
  let q_hi := q / 2 ^ (h₂ - h₁)
  let q_lo := q % 2 ^ (h₂ - h₁)
  have hq : q = q_lo + 2 ^ (h₂ - h₁) * q_hi := (Nat.mod_add_div q (2 ^ (h₂ - h₁))).symm
  have hq_lo : q_lo < 2 ^ (h₂ - h₁) := Nat.mod_lt q (by positivity)
  have hpow : 2 ^ h₁ * 2 ^ (h₂ - h₁) = 2 ^ h₂ := by rw [← pow_add]; congr 1; omega
  have hexp_r : 2 ^ h₁ * q + r = 2 ^ h₂ * q_hi + (2 ^ h₁ * q_lo + r) := by
    calc
      2 ^ h₁ * q + r = 2 ^ h₁ * (q_lo + 2 ^ (h₂ - h₁) * q_hi) + r := by rw [← hq]
      _ = (2 ^ h₁ * 2 ^ (h₂ - h₁)) * q_hi + (2 ^ h₁ * q_lo + r) := by ring
      _ = 2 ^ h₂ * q_hi + (2 ^ h₁ * q_lo + r) := by rw [hpow]
  have hexp_0 : 2 ^ h₁ * q = 2 ^ h₂ * q_hi + 2 ^ h₁ * q_lo := by
    have := hexp_r
    omega
  have hlt_r : 2 ^ h₁ * q_lo + r < 2 ^ h₂ := by
    have hlo1 : q_lo + 1 ≤ 2 ^ (h₂ - h₁) := hq_lo
    calc
      2 ^ h₁ * q_lo + r < 2 ^ h₁ * q_lo + 2 ^ h₁ := Nat.add_lt_add_left hr _
      _ = 2 ^ h₁ * (q_lo + 1) := by ring
      _ ≤ 2 ^ h₁ * 2 ^ (h₂ - h₁) := Nat.mul_le_mul_left _ hlo1
      _ = 2 ^ h₂ := hpow
  have hlt_0 : 2 ^ h₁ * q_lo < 2 ^ h₂ := lt_of_le_of_lt (Nat.le_add_right _ _) hlt_r
  rw [hexp_r, hexp_0, blockMean_on_subblock ℓ h₂ q_hi hlt_r g,
    blockMean_on_subblock ℓ h₂ q_hi hlt_0 g]

/-- **Orthogonality of Subblock Residual**: `g - blockMean ℓ h g` is orthogonal on
`Finset.range (2^ℓ)` (`h ≤ ℓ`) to every function `ψ` constant on `2^h`-subblocks. -/
theorem blockMean_residual_orthogonal {ℓ h : ℕ} (hh : h ≤ ℓ) (g ψ : ℕ → ℝ)
    (hψ : ∀ q, ∀ r < 2 ^ h, ψ (2 ^ h * q + r) = ψ (2 ^ h * q)) :
    ∑ x ∈ Finset.range (2 ^ ℓ), (g x - blockMean ℓ h g x) * ψ x = 0 := by
  rw [sum_range_aligned_subblocks hh]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hrew : ∀ r ∈ Finset.range (2 ^ h),
      (g (2 ^ h * q + r) - blockMean ℓ h g (2 ^ h * q + r)) * ψ (2 ^ h * q + r) =
        (g (2 ^ h * q + r) - blockMean ℓ h g (2 ^ h * q)) * ψ (2 ^ h * q) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [blockMean_on_subblock ℓ h q hr g, hψ q r hr]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
  have hzero :
      ∑ r ∈ Finset.range (2 ^ h), (g (2 ^ h * q + r) - blockMean ℓ h g (2 ^ h * q)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold blockMean
    have hdiv0 : (2 ^ h * q) / 2 ^ h = q := Nat.mul_div_right q (by positivity : 0 < 2 ^ h)
    rw [hdiv0]
    have hne : (2 ^ h : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  rw [hzero, zero_mul]

/-- **Unnormalized Nested Dyadic Subblock Squared-Norm Identity (`W1879` Replay line 255)**:
For all `h₁ ≤ h₂ ≤ ℓ`,
`∑_{x < 2^ℓ} (g x - P_{h₂} g x)^2 - ∑_{x < 2^ℓ} (g x - P_{h₁} g x)^2 =
 ∑_{x < 2^ℓ} (P_{h₁} g x - P_{h₂} g x)^2`. -/
theorem nested_blockMean_sum_sq_diff {ℓ h₁ h₂ : ℕ}
    (hh₁₂ : h₁ ≤ h₂) (hh₂ℓ : h₂ ≤ ℓ) (g : ℕ → ℝ) :
    (∑ x ∈ Finset.range (2 ^ ℓ), (g x - blockMean ℓ h₂ g x) ^ 2) -
        (∑ x ∈ Finset.range (2 ^ ℓ), (g x - blockMean ℓ h₁ g x) ^ 2) =
      ∑ x ∈ Finset.range (2 ^ ℓ), (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x) ^ 2 := by
  have hpyth : ∀ x : ℕ,
      (g x - blockMean ℓ h₂ g x) ^ 2 =
        (g x - blockMean ℓ h₁ g x) ^ 2 +
          (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x) ^ 2 +
          2 * ((g x - blockMean ℓ h₁ g x) * (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x)) := by
    intro x; ring
  simp_rw [hpyth]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have horth := blockMean_residual_orthogonal (le_trans hh₁₂ hh₂ℓ) g
    (fun x => blockMean ℓ h₁ g x - blockMean ℓ h₂ g x)
    (fun q r hr => by
      rw [blockMean_on_subblock ℓ h₁ q hr g,
        blockMean_coarse_const_on_fine hh₁₂ q hr g])
  rw [horth, mul_zero, add_zero]
  ring

/-- **Nested Dyadic Subblock-Projection Variance Identity (`W1879` §5 lines 189–190)**:
For all `h₁ ≤ h₂ ≤ ℓ`,
`𝔼[(g - blockMean ℓ h₂ g)^2] - 𝔼[(g - blockMean ℓ h₁ g)^2] =
 𝔼[(blockMean ℓ h₁ g - blockMean ℓ h₂ g)^2]`. -/
theorem nested_blockMean_variance_identity {ℓ h₁ h₂ : ℕ}
    (hh₁₂ : h₁ ≤ h₂) (hh₂ℓ : h₂ ≤ ℓ) (g : ℕ → ℝ) :
    blockExpect ℓ (fun x => (g x - blockMean ℓ h₂ g x) ^ 2) -
        blockExpect ℓ (fun x => (g x - blockMean ℓ h₁ g x) ^ 2) =
      blockExpect ℓ (fun x => (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x) ^ 2) := by
  unfold blockExpect
  rw [← mul_sub, nested_blockMean_sum_sq_diff hh₁₂ hh₂ℓ g]

/-- Equivalent form in terms of `localVariation`: `V_{h₂} - V_{h₁} = 𝔼[(P_{h₁} g - P_{h₂} g)^2]`. -/
theorem localVariation_sub_eq {ℓ h₁ h₂ : ℕ}
    (hh₁₂ : h₁ ≤ h₂) (hh₂ℓ : h₂ ≤ ℓ) (g : ℕ → ℝ) :
    localVariation ℓ h₂ g - localVariation ℓ h₁ g =
      blockExpect ℓ (fun x => (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x) ^ 2) :=
  nested_blockMean_variance_identity hh₁₂ hh₂ℓ g

/-- **Monotonicity of Local Variation (`W1879` §5 line 184)**: `V_{h₁} ≤ V_{h₂}` for all
`h₁ ≤ h₂ ≤ ℓ`. -/
theorem localVariation_mono {ℓ h₁ h₂ : ℕ}
    (hh₁₂ : h₁ ≤ h₂) (hh₂ℓ : h₂ ≤ ℓ) (g : ℕ → ℝ) :
    localVariation ℓ h₁ g ≤ localVariation ℓ h₂ g := by
  have hdiff := localVariation_sub_eq hh₁₂ hh₂ℓ g
  have hnn : 0 ≤ blockExpect ℓ (fun x => (blockMean ℓ h₁ g x - blockMean ℓ h₂ g x) ^ 2) := by
    unfold blockExpect
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  linarith

/-! ### Exact Binomial Odd-Count Distribution & Odd-`S` Central Binomial Synthetic Control -/

/-- Step-`n` parity split over `Finset.range (2^(n + 1))` into lifts `r` and `r + 2^n`. -/
lemma sum_oddCount_range_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (Φ : ℕ → M) :
    ∑ w ∈ Finset.range (2 ^ (n + 1)), Φ (Cycles.oddCount w (n + 1)) =
      ∑ r ∈ Finset.range (2 ^ n),
        (Φ (Cycles.oddCount r n) + Φ (Cycles.oddCount r n + 1)) := by
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
  rw [hpow, sum_range_mul_add (by positivity : 0 < 2 ^ n)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [hr2, Finset.sum_pair (by decide), mul_zero, add_zero, mul_one]
  have hmod : (r + 2 ^ n) % 2 ^ n = r % 2 ^ n := by
    simp
  have hcount : Cycles.oddCount (r + 2 ^ n) n = Cycles.oddCount r n :=
    oddCount_eq_of_mod_eq hmod
  have hp : T₁^[n] (r + 2 ^ n) % 2 = (T₁^[n] r + 1) % 2 := by
    simpa using iterate_add_two_pow_mul_mod_two r 1 n
  rw [Cycles.oddCount_succ, Cycles.oddCount_succ, hcount, hp]
  rcases Nat.mod_two_eq_zero_or_one (T₁^[n] r) with h0 | h1
  · have h01 : (T₁^[n] r + 1) % 2 = 1 := by omega
    rw [h0, h01, add_zero]
  · have h10 : (T₁^[n] r + 1) % 2 = 0 := by omega
    rw [h1, h10, add_zero, add_comm]

/-- **Exact Binomial Odd-Count Distribution**: among `w ∈ Finset.range (2^n)`, the number of
residues with `oddCount w n = k` is `Nat.choose n k`. -/
theorem card_oddCount_eq (n k : ℕ) :
    ({w ∈ Finset.range (2 ^ n) | Cycles.oddCount w n = k}).card = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => decide
      | succ k =>
          have h0 : Finset.range (2 ^ 0) = {0} := by decide
          rw [h0]
          simp [Affine.oddCount_zero]
  | succ n ih =>
      have hcard_as_sum : ∀ m c : ℕ,
          ({w ∈ Finset.range (2 ^ m) | Cycles.oddCount w m = c}).card =
            ∑ w ∈ Finset.range (2 ^ m), if Cycles.oddCount w m = c then 1 else 0 :=
        fun m c => Finset.card_filter _ _
      rw [hcard_as_sum,
        sum_oddCount_range_succ n (fun c => if c = k then (1 : ℕ) else 0),
        Finset.sum_add_distrib]
      cases k with
      | zero =>
          have hzero :
              ∑ r ∈ Finset.range (2 ^ n), (if Cycles.oddCount r n + 1 = 0 then 1 else 0) = 0 := by
            simp
          rw [hzero, add_zero, ← hcard_as_sum, ih 0, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
          have hsucc :
              ∑ r ∈ Finset.range (2 ^ n),
                  (if Cycles.oddCount r n + 1 = k + 1 then (1 : ℕ) else 0) =
                ∑ r ∈ Finset.range (2 ^ n),
                  if Cycles.oddCount r n = k then 1 else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp
          rw [hsucc, ← hcard_as_sum, ← hcard_as_sum, ih (k + 1), ih k,
            Nat.choose_succ_succ, Nat.add_comm]

/-- Synthetic fixed-horizon control label `f_*(x) = 1_{2 · oddCount x S < S}`
(`W1879` §5 line 195 & Replay line 226). -/
def syntheticControl (S x : ℕ) : ℤ :=
  if 2 * Cycles.oddCount x S < S then 1 else 0

/-- **Odd-`S` Central Binomial Synthetic Control Identity (`W1879` §5 lines 195–200 &
Replay line 227)** for `S = 2 * m + 1`:
`∑_{x ∈ Finset.range (2^(2m + 1))} (-1)^x * f_*(x) = Nat.choose (2 * m) m`. -/
theorem syntheticControl_signed_sum_two_mul_add_one (m : ℕ) :
    ∑ x ∈ Finset.range (2 ^ (2 * m + 1)),
        (-1 : ℤ) ^ x * syntheticControl (2 * m + 1) x =
      (Nat.choose (2 * m) m : ℤ) := by
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ, Nat.mul_comm]
  rw [hpow, sum_range_two_mul_parity]
  have heven : ∀ z ∈ Finset.range (2 ^ (2 * m)),
      (-1 : ℤ) ^ (2 * z) * syntheticControl (2 * m + 1) (2 * z) =
        if 2 * Cycles.oddCount z (2 * m) < 2 * m + 1 then (1 : ℤ) else 0 := by
    intro z _
    have hsign : (-1 : ℤ) ^ (2 * z) = 1 := by
      rw [pow_mul]
      norm_num
    have hT : T₁ (2 * z) = z := by
      have hmod : (2 * z) % 2 = 0 := by omega
      rw [Cycles.T₁_even hmod]
      omega
    have hcount : Cycles.oddCount (2 * z) (2 * m + 1) = Cycles.oddCount z (2 * m) := by
      rw [Affine.oddCount_succ_left, hT]
      have hmod : (2 * z) % 2 = 0 := by omega
      rw [hmod, zero_add]
    unfold syntheticControl
    rw [hsign, one_mul, hcount]
  have hodd : ∀ z ∈ Finset.range (2 ^ (2 * m)),
      (-1 : ℤ) ^ (2 * z + 1) * syntheticControl (2 * m + 1) (2 * z + 1) =
        -(if 2 * (1 + Cycles.oddCount ((2 + 3 * z) % 2 ^ (2 * m)) (2 * m)) < 2 * m + 1
          then (1 : ℤ) else 0) := by
    intro z _
    have hsign : (-1 : ℤ) ^ (2 * z + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hT : T₁ (2 * z + 1) = 2 + 3 * z := by
      have hmod : (2 * z + 1) % 2 = 1 := by omega
      rw [Cycles.T₁_odd hmod]
      omega
    have hcount :
        Cycles.oddCount (2 * z + 1) (2 * m + 1) =
          1 + Cycles.oddCount ((2 + 3 * z) % 2 ^ (2 * m)) (2 * m) := by
      rw [Affine.oddCount_succ_left, hT, oddCount_mod_two_pow]
      have hmod : (2 * z + 1) % 2 = 1 := by omega
      rw [hmod]
    unfold syntheticControl
    rw [hsign, neg_one_mul, hcount]
  rw [Finset.sum_congr rfl heven, Finset.sum_congr rfl hodd, Finset.sum_neg_distrib]
  have hcop : Nat.Coprime (2 ^ (2 * m)) 3 := by
    simpa using (Nat.Coprime.pow (2 * m) 1 (by decide : Nat.Coprime 2 3))
  rw [sum_range_coprime_affine_mod 2 (by positivity : 0 < 2 ^ (2 * m)) hcop
    (fun w => if 2 * (1 + Cycles.oddCount w (2 * m)) < 2 * m + 1 then (1 : ℤ) else 0)]
  have hsub :
      (∑ z ∈ Finset.range (2 ^ (2 * m)),
          if 2 * Cycles.oddCount z (2 * m) < 2 * m + 1 then (1 : ℤ) else 0) +
        -(∑ w ∈ Finset.range (2 ^ (2 * m)),
          if 2 * (1 + Cycles.oddCount w (2 * m)) < 2 * m + 1 then (1 : ℤ) else 0) =
        ∑ w ∈ Finset.range (2 ^ (2 * m)),
          if Cycles.oddCount w (2 * m) = m then (1 : ℤ) else 0 := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : Cycles.oddCount w (2 * m) < m
    · have ha : 2 * Cycles.oddCount w (2 * m) < 2 * m + 1 := by omega
      have hb : 2 * (1 + Cycles.oddCount w (2 * m)) < 2 * m + 1 := by omega
      have hc : Cycles.oddCount w (2 * m) ≠ m := by omega
      simp [ha, hb, hc]
    · by_cases h2 : Cycles.oddCount w (2 * m) = m
      · have ha : 2 * Cycles.oddCount w (2 * m) < 2 * m + 1 := by omega
        have hb : ¬(2 * (1 + Cycles.oddCount w (2 * m)) < 2 * m + 1) := by omega
        rw [if_pos ha, if_neg hb, if_pos h2]
        ring
      · have ha : ¬(2 * Cycles.oddCount w (2 * m) < 2 * m + 1) := by omega
        have hb : ¬(2 * (1 + Cycles.oddCount w (2 * m)) < 2 * m + 1) := by omega
        rw [if_neg ha, if_neg hb, if_neg h2]
        ring
  rw [hsub]
  have hcard := card_oddCount_eq (2 * m) m
  have hcast :
      (∑ w ∈ Finset.range (2 ^ (2 * m)),
          if Cycles.oddCount w (2 * m) = m then (1 : ℤ) else 0) =
        (({w ∈ Finset.range (2 ^ (2 * m)) | Cycles.oddCount w (2 * m) = m}).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> rfl
  rw [hcast, hcard]

/-- **Odd-`S` Central Binomial Synthetic Control Identity (`W1879` §5 lines 195–200 &
Replay line 227)** for any odd `S` (`S % 2 = 1`):
`∑_{x ∈ Finset.range (2^S)} (-1)^x * f_*(x) = Nat.choose (S - 1) ((S - 1) / 2)`. -/
theorem syntheticControl_signed_sum {S : ℕ} (hS : S % 2 = 1) :
    ∑ x ∈ Finset.range (2 ^ S), (-1 : ℤ) ^ x * syntheticControl S x =
      (Nat.choose (S - 1) ((S - 1) / 2) : ℤ) := by
  let m := (S - 1) / 2
  have hSm : S = 2 * m + 1 := by omega
  have hS1 : S - 1 = 2 * m := by omega
  have hdiv : (S - 1) / 2 = m := rfl
  rw [hdiv, hS1, hSm]
  exact syntheticControl_signed_sum_two_mul_add_one m

/-- Normalized expectation form of the odd-`S` synthetic control (`W1879` §5 lines 198–199):
`√S * 𝔼_{x < 2^S}[(-1)^x f_*(x)] = (1 / 2) * √S * (Nat.choose (S - 1) ((S - 1) / 2) / 2^(S - 1))`. -/
theorem syntheticControl_normalized_expectation {S : ℕ} (hS : S % 2 = 1) :
    Real.sqrt (S : ℝ) *
        blockExpect S (fun x => (-1 : ℝ) ^ x * (syntheticControl S x : ℝ)) =
      (1 / 2 : ℝ) * Real.sqrt (S : ℝ) *
        ((Nat.choose (S - 1) ((S - 1) / 2) : ℝ) / (2 ^ (S - 1) : ℝ)) := by
  unfold blockExpect
  have hsum_int := syntheticControl_signed_sum hS
  have hsum_real :
      ∑ x ∈ Finset.range (2 ^ S), (-1 : ℝ) ^ x * (syntheticControl S x : ℝ) =
        (Nat.choose (S - 1) ((S - 1) / 2) : ℝ) := by
    exact_mod_cast hsum_int
  rw [hsum_real]
  have hS_pos : 1 ≤ S := by omega
  have hpow : (2 : ℝ) ^ S = 2 * (2 : ℝ) ^ (S - 1) := by
    conv_lhs => rw [show S = (S - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  have hne : (2 : ℝ) ^ (S - 1) ≠ 0 := by positivity
  field_simp [hne]

/-! ### Reproducible Concrete Replay Certificate at `S = 7` (`W1879` §6) -/

/-- Exact integer subblock sum `∑_{r < 2^h} f(2^h * (x / 2^h) + r)` for `decide +kernel`
verification of the nested dyadic squared-norm identity at `S = 7`. -/
def blockSumInt (h : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (2 ^ h), f (2 ^ h * (x / 2 ^ h) + r)

/-- **Kernel-Verified Replay Certificate at `S = 7` (`W1879` §6 lines 221–259)**:
Certifies by `decide +kernel`:
1. Exact odd-`S` synthetic control signed sum `∑_{x < 128} (-1)^x f_*(x) = C(6, 3) = 20`;
2. Strict count order before tie, exact stopped-gap mass `d * 2^(7 - h)`, and exact tie-cylinder
   cancellation `= 0` at `S = 7, t = 5` across shifts `A ∈ {0, 1, -1, 5}` and prescriptions
   `(h = 1, u = 0, u' = 1)`, `(h = 2, u = 0, u' = 3)`, `(h = 3, u = 1, u' = 7)`;
3. Cross-multiplied nested dyadic subblock squared-norm identity at `S = 7` for `h ∈ {1, 2, 3}`;
4. All `9` `EML × EML` cases of `|C(X, Y) - (f(X) - f(Y))| ≤ b₀(X) + b₀(Y)`. -/
theorem replay_certificate_S7 :
    -- (1) Odd-S central binomial synthetic control at S = 7: sum == C(6, 3) == 20
    (∑ x ∈ Finset.range (2 ^ 7), (-1 : ℤ) ^ x * syntheticControl 7 x = Nat.choose 6 3) ∧
    (Nat.choose 6 3 = 20) ∧
    -- (2) Stopped-gap mass, strict positivity before tie, & tie cancellation at S = 7, t = 5
    (∀ A ∈ ([0, 1, -1, 5] : List ℤ),
      (∀ j ∈ Finset.range (2 ^ 6),
        firstTie 0 7 1 5 0 1 A j = none →
          Cycles.oddCount (pairedX 0 1 0 j) 5 < Cycles.oddCount (pairedY 0 7 1 1 A j) 5) ∧
      (∑ j ∈ (Finset.range (2 ^ 6)).filter (fun j => firstTie 0 7 1 5 0 1 A j = none),
        ((Cycles.oddCount (pairedY 0 7 1 1 A j) 5 : ℤ) -
          (Cycles.oddCount (pairedX 0 1 0 j) 5 : ℤ)) = 1 * 2 ^ 6) ∧
      (∑ j ∈ (Finset.range (2 ^ 6)).filter (fun j => (firstTie 0 7 1 5 0 1 A j).isSome),
        (syntheticControl 7 (pairedX 0 1 0 j) - syntheticControl 7 (pairedY 0 7 1 1 A j)) = 0)) ∧
    (∀ A ∈ ([0, 1, -1, 5] : List ℤ),
      (∑ j ∈ (Finset.range (2 ^ 5)).filter (fun j => firstTie 0 7 2 5 0 3 A j = none),
        ((Cycles.oddCount (pairedY 0 7 2 3 A j) 5 : ℤ) -
          (Cycles.oddCount (pairedX 0 2 0 j) 5 : ℤ)) = 2 * 2 ^ 5) ∧
      (∑ j ∈ (Finset.range (2 ^ 5)).filter (fun j => (firstTie 0 7 2 5 0 3 A j).isSome),
        (syntheticControl 7 (pairedX 0 2 0 j) - syntheticControl 7 (pairedY 0 7 2 3 A j)) = 0)) ∧
    (∀ A ∈ ([0, 1, -1, 5] : List ℤ),
      (∑ j ∈ (Finset.range (2 ^ 4)).filter (fun j => firstTie 0 7 3 5 1 7 A j = none),
        ((Cycles.oddCount (pairedY 0 7 3 7 A j) 5 : ℤ) -
          (Cycles.oddCount (pairedX 0 3 1 j) 5 : ℤ)) = 1 * 2 ^ 4) ∧
      (∑ j ∈ (Finset.range (2 ^ 4)).filter (fun j => (firstTie 0 7 3 5 1 7 A j).isSome),
        (syntheticControl 7 (pairedX 0 3 1 j) - syntheticControl 7 (pairedY 0 7 3 7 A j)) = 0)) ∧
    -- (3) Nested dyadic subblock squared-norm identity at S = 7 for h = 1, 2, 3
    (∀ h ∈ ([1, 2, 3] : List ℕ),
      (∑ x ∈ Finset.range 128,
          ((2 ^ (2 * h) : ℤ) * syntheticControl 7 x -
            blockSumInt (2 * h) (syntheticControl 7) x) ^ 2) -
        (2 ^ (2 * h) : ℤ) * (∑ x ∈ Finset.range 128,
          ((2 ^ h : ℤ) * syntheticControl 7 x -
            blockSumInt h (syntheticControl 7) x) ^ 2) =
      ∑ x ∈ Finset.range 128,
        ((2 ^ h : ℤ) * blockSumInt h (syntheticControl 7) x -
          blockSumInt (2 * h) (syntheticControl 7) x) ^ 2) ∧
    -- (4) All 9 EML x EML cases of |C(X, Y) - (f(X) - f(Y))| <= b0(X) + b0(Y) at w = 2, v = 5
    (∀ tx ∈ ([1, 4, 8] : List ℕ), ∀ ty ∈ ([1, 4, 8] : List ℕ),
      |splitCertInt id 2 5 tx ty - (afterEarlyIndInt id 2 tx - afterEarlyIndInt id 2 ty)| ≤
        middleIndInt id 2 5 tx + middleIndInt id 2 5 ty) := by
  decide +kernel

end Collatz.CentralLowWordSplits
