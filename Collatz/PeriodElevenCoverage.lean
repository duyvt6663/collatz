import Collatz.PeriodEleven

/-!
# Short inverse paths for translated inputs

A unit is an integer with nonzero residue modulo three. At each unit
one can invert one odd departure in at most four steps and retain a
unit. The resulting paths lift to an entire arithmetic progression of
targets. A further congruence allows a run of odd departures before
the lifted path.
-/

namespace Collatz.PeriodEleven.Coverage

open Collatz.Affine Collatz.Cycles

/-- The same word reaches every translate, preserving its odd count. -/
theorem lifted_path {y z j K : ℕ} (ht : T₁^[j] y = z) (ho : oddCount y j = K) (w : ℕ) :
    T₁^[j] (y + 2 ^ j * w) = z + 3 ^ K * w ∧ oddCount (y + 2 ^ j * w) j = K := by
  constructor
  · rw [iterate_add_two_pow_mul, ht, ho]
  · exact (oddCount_eq_of_modEq (by simp [Nat.ModEq])).trans ho

/-- Six small paths cover the units modulo nine. Lifting with a multiple
of three preserves the residue of the predecessor modulo three. -/
theorem unit_predecessor {z : ℕ} (hz : z % 3 ≠ 0) :
    ∃ y j : ℕ, y % 3 ≠ 0 ∧ j ≤ 4 ∧ T₁^[j] y = z ∧ oddCount y j = 1 := by
  have small : ∃ a j : ℕ, a % 3 ≠ 0 ∧ j ≤ 4 ∧ T₁^[j] a = z % 9 ∧ oddCount a j = 1 := by
    have hr : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨
        z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases hr with h | h | h | h | h | h <;> rw [h]
    · exact ⟨5, 4, by decide +kernel⟩
    · exact ⟨1, 1, by decide +kernel⟩
    · exact ⟨5, 2, by decide +kernel⟩
    · exact ⟨13, 3, by decide +kernel⟩
    · exact ⟨37, 4, by decide +kernel⟩
    · exact ⟨5, 1, by decide +kernel⟩
  obtain ⟨a, j, ha, hj, ht, ho⟩ := small
  obtain ⟨hp, hq⟩ := lifted_path ht ho (3 * (z / 9))
  rw [show z % 9 + 3 ^ 1 * (3 * (z / 9)) = z by rw [pow_one]; omega] at hp
  refine ⟨_, j, ?_, hj, hp, hq⟩
  rw [mul_left_comm]
  omega

/-- The affine numerator is nonnegative, so an upper bound on the
length gives a height bound for any input with this odd count. -/
theorem path_bound {y z j K J : ℕ} (ht : T₁^[j] y = z) (ho : oddCount y j = K)
    (hj : j ≤ J) : y * 3 ^ K ≤ 2 ^ J * z := by
  have h := two_pow_mul_iterate y j
  rw [ht, ho] at h
  calc
    y * 3 ^ K ≤ 2 ^ j * z := by rw [mul_comm, h]; omega
    _ ≤ 2 ^ J * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)

/-- A unit target has a unit predecessor with any prescribed odd count.
Every additional odd departure costs at most four shortcut steps. -/
theorem unit_path {z : ℕ} (hz : z % 3 ≠ 0) (K : ℕ) :
    ∃ y j : ℕ, y % 3 ≠ 0 ∧ j ≤ 4 * K ∧ T₁^[j] y = z ∧ oddCount y j = K ∧
      y * 3 ^ K ≤ 2 ^ (4 * K) * z := by
  induction K with
  | zero => exact ⟨z, 0, hz, by simp⟩
  | succ K ih =>
    obtain ⟨x, j, hx, hj, ht, ho, _⟩ := ih
    obtain ⟨y, i, hy, hi, hit, hio⟩ := unit_predecessor hx
    have hlen : i + j ≤ 4 * (K + 1) := by omega
    have hp : T₁^[i + j] y = z := by rw [iterate_add', hit, ht]
    have hq : oddCount y (i + j) = K + 1 := by rw [oddCount_add, hit, hio, ho, add_comm]
    exact ⟨y, i + j, hy, hlen, hp, hq, path_bound hp hq hlen⟩

/-- A block of trailing ones gives a run of odd departures. -/
theorem all_odd_add_one {x k v : ℕ} (h : x + 1 = 2 ^ k * v) :
    T₁^[k] x + 1 = 3 ^ k * v ∧ oddCount x k = k := by
  induction k generalizing x v with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    have hx : x % 2 = 1 := by omega
    have step : T₁ x + 1 = 2 ^ k * (3 * v) := by
      rw [T₁_odd hx, mul_left_comm]
      omega
    obtain ⟨ht, ho⟩ := ih step
    rw [Function.iterate_succ_apply, ht, pow_succ, mul_assoc, oddCount_succ_left, hx, ho,
      add_comm 1]
    exact ⟨rfl, rfl⟩

/-- Every endpoint one below a positive multiple of three to the
power k has an explicit inverse with k consecutive odd departures. -/
theorem all_odd (k w : ℕ) :
    T₁^[k] (2 ^ k * (w + 1) - 1) = 3 ^ k * (w + 1) - 1 ∧
      oddCount (2 ^ k * (w + 1) - 1) k = k := by
  obtain ⟨ht, ho⟩ := all_odd_add_one
    (Nat.sub_add_cancel (show 1 ≤ 2 ^ k * (w + 1) from Nat.mul_pos (by positivity) (by omega)))
  exact ⟨by omega, ho⟩

/-- An aligned shift prepends an all-odd block to the original path.
The endpoint shift stays unchanged when the block is prepended. -/
theorem shifted_path {y z j K k v w : ℕ} (ht : T₁^[j] y = z) (ho : oddCount y j = K)
    (align : y + 2 ^ j * w + 1 = 3 ^ k * v) :
    T₁^[k + j] (2 ^ k * v - 1) = z + 3 ^ K * w ∧
      oddCount (2 ^ k * v - 1) (k + j) = k + K := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at align)
  obtain ⟨hp, hq⟩ := all_odd_add_one
    (Nat.sub_add_cancel (show 1 ≤ 2 ^ k * v from Nat.mul_pos (by positivity) hv))
  have eq : T₁^[k] (2 ^ k * v - 1) = y + 2 ^ j * w := by omega
  obtain ⟨hs, hr⟩ := lifted_path ht ho w
  rw [iterate_add', oddCount_add, eq, hq, hs, hr]
  exact ⟨rfl, rfl⟩

/-- The affine shift is a permutation modulo any power of three.
The residue placing its output at minus one works for all later digits. -/
theorem aligned_class (y a k : ℕ) :
    ∃ r < 3 ^ k, ∀ t : ℕ, 3 ^ k ∣ y + 2 ^ a * (r + 3 ^ k * t) + 1 := by
  have hp : 0 < 3 ^ k := by positivity
  let f : Fin (3 ^ k) → Fin (3 ^ k) := fun s =>
    ⟨(y + 2 ^ a * s.val + 1) % (3 ^ k), Nat.mod_lt _ hp⟩
  have hf : Function.Injective f := by
    intro s t he
    have hm : y + 2 ^ a * s.val + 1 ≡ y + 2 ^ a * t.val + 1 [MOD 3 ^ k] :=
      congrArg Fin.val he
    have hc : Nat.Coprime (3 ^ k) (2 ^ a) := Nat.Coprime.pow _ _ (by decide)
    have hst := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl y)
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm))
    exact Fin.ext (hst.eq_of_lt_of_lt s.isLt t.isLt)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hf ⟨0, hp⟩
  have h : 3 ^ k ∣ y + 2 ^ a * r.val + 1 :=
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val hr)
  refine ⟨r.val, r.isLt, fun t => ?_⟩
  rw [show y + 2 ^ a * (r.val + 3 ^ k * t) + 1 =
    y + 2 ^ a * r.val + 1 + 3 ^ k * (2 ^ a * t) by ring]
  exact dvd_add h (dvd_mul_right _ _)

/-- After K ternary digits have been fixed, one choice of the next k
digits provides short positive predecessors on the whole progression.
Both the length and the odd count are uniform in its free parameter. -/
theorem progression_of_path {y z j K : ℕ} (hz : 0 < z)
    (ht : T₁^[j] y = z) (ho : oddCount y j = K)
    (h k : ℕ) :
    ∃ r < 3 ^ k, ∀ t : ℕ,
      let Z := z + 3 ^ K * (2 ^ h * (r + 3 ^ k * t))
      ∃ x : ℕ, 0 < x ∧ T₁^[k + j] x = Z ∧ oddCount x (k + j) = k + K ∧
        x * 3 ^ (k + K) ≤ 2 ^ (k + j) * Z := by
  obtain ⟨r, hr, ha⟩ := aligned_class y (j + h) k
  refine ⟨r, hr, fun t => ?_⟩
  obtain ⟨v, hv⟩ := ha t
  rw [pow_add, mul_assoc] at hv
  obtain ⟨hp, hq⟩ := shifted_path ht ho hv
  refine ⟨_, ?_, hp, hq, path_bound hp hq le_rfl⟩
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Function.iterate_fixed (show T₁ 0 = 0 by rfl)] at hp
  omega

/-- An unconditional length bound for a unit target. -/
theorem coverage_progression {z : ℕ} (hz : z % 3 ≠ 0) (h K k : ℕ) :
    ∃ j ≤ 4 * K, ∃ r < 3 ^ k, ∀ t : ℕ,
      let Z := z + 3 ^ K * (2 ^ h * (r + 3 ^ k * t))
      ∃ x : ℕ, 0 < x ∧ T₁^[k + j] x = Z ∧ oddCount x (k + j) = k + K ∧
        x * 3 ^ (k + K) ≤ 2 ^ (k + 4 * K) * Z := by
  obtain ⟨y, j, _, hj, ht, ho, _⟩ := unit_path hz K
  obtain ⟨r, hr, ha⟩ := progression_of_path (by omega : 0 < z) ht ho h k
  refine ⟨j, hj, r, hr, fun t => ?_⟩
  obtain ⟨x, hx, hp, hq, _⟩ := ha t
  exact ⟨x, hx, hp, hq, path_bound hp hq (Nat.add_le_add_left hj k)⟩

/-- At every unit one can invert K odd departures in at most J steps. -/
def InverseBound (K J : ℕ) : Prop :=
  ∀ z : ℕ, z % 3 ≠ 0 → ∃ y j : ℕ, j ≤ J ∧ T₁^[j] y = z ∧ oddCount y j = K

theorem four_mul_bound (K : ℕ) : InverseBound K (4 * K) := by
  intro z hz
  obtain ⟨y, j, _, hj, ht, ho, _⟩ := unit_path hz K
  exact ⟨y, j, hj, ht, ho⟩

/-- The finite computation needed for the sharper duration estimate.
Only units below three to the eleventh power occur in the premise. -/
def TenOddTable : Prop :=
  ∀ v < 177147, v % 3 ≠ 0 → ∃ y j : ℕ,
    y % 3 ≠ 0 ∧ j ≤ 25 ∧ T₁^[j] y = v ∧ oddCount y j = 10

/-- One extra ternary digit preserves the unit at the next block. -/
theorem ten_odd_path (table : TenOddTable) {z : ℕ} (hz : z % 3 ≠ 0) :
    ∃ y j : ℕ, y % 3 ≠ 0 ∧ j ≤ 25 ∧ T₁^[j] y = z ∧ oddCount y j = 10 := by
  have hr : z % 177147 % 3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 177147)]
  obtain ⟨a, j, ha, hj, ht, ho⟩ := table _ (Nat.mod_lt z (by decide)) hr
  obtain ⟨hp, hq⟩ := lifted_path ht ho (3 * (z / 177147))
  rw [show z % 177147 + 3 ^ 10 * (3 * (z / 177147)) = z by norm_num; omega] at hp
  refine ⟨_, j, ?_, hj, hp, hq⟩
  rw [mul_left_comm]
  omega

/-- Conditional on the finite table, concatenate blocks of ten.
The four-step bound handles the final ten or fewer odd departures. -/
theorem bound_of_table (table : TenOddTable) (K : ℕ) :
    InverseBound K (5 * K / 2 + 20) := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro z hz
    by_cases small : K ≤ 10
    · obtain ⟨y, j, hj, ht, ho⟩ := four_mul_bound K z hz
      exact ⟨y, j, by omega, ht, ho⟩
    obtain ⟨x, j, hx, hj, ht, ho⟩ := ten_odd_path table hz
    obtain ⟨y, i, hi, hit, hio⟩ := ih (K - 10) (by omega) x hx
    refine ⟨y, i + j, by omega, ?_, ?_⟩
    · rw [iterate_add', hit, ht]
    · rw [oddCount_add, hit, hio, ho]
      omega

/-- A single residue of the shift works simultaneously for any finite
list of unit positions. Stage i uses k i more digits after K i have
already been fixed. One may use four_mul_bound or a sharper estimate. -/
theorem simultaneous_coverage (n h : ℕ) (P K k J : ℕ → ℕ)
    (init : K 0 = 1) (step : ∀ i, K (i + 1) = K i + k i)
    (units : ∀ i < n, P i % 3 ≠ 0)
    (bound : ∀ i < n, InverseBound (K i) (J i)) :
    ∃ u < 3 ^ K n, u % 3 = 0 ∧ ∀ i < n, ∃ j ≤ J i, ∀ t : ℕ,
      let X := P i + 2 ^ h * (u + 3 ^ K n * t)
      ∃ x : ℕ, 0 < x ∧ T₁^[k i + j] x = X ∧ oddCount x (k i + j) = K (i + 1) ∧
        x * 3 ^ K (i + 1) ≤ 2 ^ (k i + j) * X := by
  have pos (i : ℕ) : 0 < K i := by
    induction i with
    | zero => omega
    | succ i ih => rw [step]; omega
  induction n with
  | zero => exact ⟨0, by positivity, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hu3, old⟩ := ih (fun i hi => units i (by omega)) (fun i hi => bound i (by omega))
    have hz : (P n + 2 ^ h * u) % 3 ≠ 0 := by
      simpa [Nat.add_mod, Nat.mul_mod, hu3] using units n (by omega)
    obtain ⟨y, j, hj, ht, ho⟩ := bound n (by omega) _ hz
    have hp : 0 < P n + 2 ^ h * u := by omega
    obtain ⟨r, hr, fresh⟩ := progression_of_path hp ht ho h (k n)
    have hpow : (3 : ℕ) ^ K (n + 1) = 3 ^ K n * 3 ^ k n := by rw [step, pow_add]
    refine ⟨u + 3 ^ K n * r, ?_, ?_, ?_⟩
    · rw [hpow]
      calc
        _ < 3 ^ K n + 3 ^ K n * r := by omega
        _ = 3 ^ K n * (r + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hr
    · have hd := dvd_pow_self 3 (pos n).ne'
      exact Nat.mod_eq_zero_of_dvd
        (dvd_add (Nat.dvd_of_mod_eq_zero hu3) (dvd_mul_of_dvd_left hd r))
    · intro i hi
      have eq (t : ℕ) : u + 3 ^ K n * r + 3 ^ K (n + 1) * t =
          u + 3 ^ K n * (r + 3 ^ k n * t) := by rw [hpow]; ring
      by_cases e : i = n
      · subst i
        refine ⟨j, hj, fun t => ?_⟩
        dsimp only
        rw [eq, step n, Nat.add_comm (K n), show
          P n + 2 ^ h * (u + 3 ^ K n * (r + 3 ^ k n * t)) =
            P n + 2 ^ h * u + 3 ^ K n * (2 ^ h * (r + 3 ^ k n * t)) by ring]
        exact fresh t
      · obtain ⟨l, hl, prev⟩ := old i (by omega)
        refine ⟨l, hl, fun t => ?_⟩
        dsimp only
        rw [eq]
        exact prev (r + 3 ^ k n * t)

end Collatz.PeriodEleven.Coverage
