import DRise

/-!
Referee's audit of the Descent package, written independently of the package's own audit file.

Each `example` restates one claim of the write-up by hand, using only the project's definitions
(`Collatz.T`, `Collatz.T₁`, `Collatz.ReachesOne`, `Collatz.Conjecture`, `Collatz.NoDivergentOrbits`,
`Collatz.Cycles.oddCount`) and no definition of the package, and is closed by the package's theorem.
If a statement here differed from what the package proves, this file would not compile.
-/

open Collatz

/-! The counting function: odd inputs among the first `n` shortcut steps. -/
example : T₁^[3] 7 = 26 := by decide +kernel
example : Cycles.oddCount 7 3 = 3 := by decide +kernel   -- inputs 7, 11, 17
example : Cycles.oddCount 7 4 = 3 := by decide +kernel   -- the fourth input is 26
example : Cycles.oddCount 1 6 = 3 := by decide +kernel   -- inputs 1, 2, 1, 2, 1, 2

/-! The conjecture is the project's statement. -/
example : Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, Collatz.T^[k] n = 1 := Iff.rfl

/-! The small range is proved, not assumed. -/
example (x : ℕ) (hx : 0 < x) (h : x < 36000) : ReachesOne x :=
  (Descent.hit_iff x).mpr (ManyRise.small_hit x hx h)

/-! (1) Direct descent: few enough odd inputs by some date force a drop by that date. -/
example (x n : ℕ) (hx : 36000 ≤ x) (hn : 0 < n) (hk : 401 * Cycles.oddCount x n ≤ 253 * n) :
    ∃ i, i ≤ n ∧ T₁^[i] x < x :=
  Descent.drop_by_count hx hn hk

/-! (2) The equivalence with the conjecture, the two residue classes written out. -/
example : Collatz.Conjecture ↔
    ∀ z : ℕ, 54000 ≤ z → (z % 36 = 17 ∨ z % 36 = 29) →
      ∃ n : ℕ, ¬ 3 ^ (n / 12 + 1) ∣ z + 1 ∧ 5 * Cycles.oddCount z n ≤ 3 * n := by
  rw [Descent.top_iff]
  unfold Descent.TopStart
  exact ⟨fun h z a b => h z ⟨a, b⟩, fun h z hz => h z hz.1 hz.2⟩

/-! Every start in those classes drops below itself at step two, as the write-up says. -/
example (z : ℕ) (hz : 54000 ≤ z) (hc : z % 36 = 17 ∨ z % 36 = 29) :
    z < T₁ z ∧ T₁^[2] z < z ∧ Cycles.oddCount z 2 = 1 :=
  Descent.first_two (show Descent.TopStart z from ⟨hz, hc⟩)

/-! (3) No fixed deadline, even in the class 29 mod 36 where the first allowed date is 12. -/
example (B : ℕ) : ∃ z : ℕ, 54000 ≤ z ∧ z % 36 = 29 ∧ 3 ∣ z + 1 ∧ ¬ 9 ∣ z + 1 ∧
    (∀ n : ℕ, 12 ≤ n → n ≤ B → 3 * n < 5 * Cycles.oddCount z n) ∧
    ∃ n : ℕ, B < n ∧ 12 ≤ n ∧ 5 * Cycles.oddCount z n ≤ 3 * n := by
  obtain ⟨z, hz, h⟩ := Descent.top_delay B
  unfold Descent.TopStart at hz
  exact ⟨z, hz.1, h⟩

/-! (4) One start that misses 1: arbitrarily late values on its own path fail the condition. -/
example (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∃ r : ℕ, 0 < r ∧ 54000 ≤ T₁^[i] x ∧
      (T₁^[i] x % 36 = 17 ∨ T₁^[i] x % 36 = 29) ∧ 3 ^ r ∣ T₁^[i] x + 1 ∧
      ∀ n : ℕ, 5 * Cycles.oddCount (T₁^[i] x) n ≤ 3 * n → n < 12 * r := by
  obtain ⟨i, hi, r, hr, ht, hd, h⟩ := Descent.early_only hx miss N
  unfold Descent.TopStart at ht
  exact ⟨i, hi, r, hr, ht.1, ht.2, hd, h⟩

/-! (5) The second equivalent test, scores written out: from "at most 0" to "at most -2". -/
example : Collatz.Conjecture ↔
    ∀ z : ℕ, 54000 ≤ z → (z % 18 = 11 ∨ z % 18 = 17) →
      (∃ n : ℕ, 0 < n ∧ 5 * Cycles.oddCount z n ≤ 3 * n) →
      ∃ n : ℕ, 0 < n ∧ 5 * Cycles.oddCount z n + 2 ≤ 3 * n := by
  rw [Descent.two_iff]
  unfold Descent.UpgradeStart Descent.Dip
  exact ⟨fun h z a b c => h z ⟨a, b⟩ c, fun h z hz c => h z hz.1 hz.2 c⟩

/-! (6) Escape alone. -/
example : Collatz.NoDivergentOrbits ↔
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ 3 ^ Cycles.oddCount m n < 2 ^ n :=
  Descent.no_escape_iff

/-! (7) The numbers of the write-up's example for `a = 16`. -/
example : T₁ 71474726683 = 107212090025 ∧ T₁^[2] 107212090025 = 80409067519 ∧
    107212090025 % 36 = 29 ∧ T₁^[28] 107212090025 < 71474726683 ∧
    5 * Cycles.oddCount 107212090025 29 + 2 ≤ 3 * 29 := by decide +kernel

/-! (8) The README displays the open question with the 3-adic valuation, `n ≥ 12·v₃(z+1)`, while the
package states the time bound as `¬ 3^(n/12+1) ∣ z+1`. They are the same condition: `n` is at least 12 times
every exponent `k` with `3^k ∣ z+1`. -/
theorem RefereeDescent.time_bound_iff (u n : ℕ) :
    ¬ 3 ^ (n / 12 + 1) ∣ u ↔ ∀ k : ℕ, 3 ^ k ∣ u → 12 * k ≤ n := by
  constructor
  · intro h k hk
    by_contra hlt
    exact h (dvd_trans (pow_dvd_pow 3 (by omega)) hk)
  · intro h hd
    have := h _ hd
    omega

theorem RefereeDescent.top_iff_valuation : Collatz.Conjecture ↔
    ∀ z : ℕ, 54000 ≤ z → (z % 36 = 17 ∨ z % 36 = 29) →
      ∃ n : ℕ, (∀ k : ℕ, 3 ^ k ∣ z + 1 → 12 * k ≤ n) ∧ 5 * Cycles.oddCount z n ≤ 3 * n := by
  rw [Descent.top_iff]
  unfold Descent.TopStart
  simp only [RefereeDescent.time_bound_iff]
  exact ⟨fun h z a b => h z ⟨a, b⟩, fun h z hz => h z hz.1 hz.2⟩

#print axioms RefereeDescent.time_bound_iff
#print axioms RefereeDescent.top_iff_valuation
#print axioms Descent.drop_of_deficit
#print axioms Descent.drop_by_count
#print axioms Descent.hit_by_count
#print axioms Descent.small_by_late
#print axioms Descent.late_iff
#print axioms Descent.hit_by_window
#print axioms Descent.slope_escape
#print axioms Descent.fast_tail
#print axioms Descent.no_escape_iff
#print axioms Descent.upgrade_obstruction
#print axioms Descent.upgrade_iff
#print axioms Descent.landing_iff
#print axioms Descent.two_more
#print axioms Descent.two_obstruction
#print axioms Descent.two_iff
#print axioms Descent.exact_delay
#print axioms Descent.least_on_path
#print axioms Descent.Least.survives
#print axioms Descent.test_iff
#print axioms Descent.residual_iff
#print axioms Descent.odd_excess
#print axioms Descent.hard_family
#print axioms Descent.hard_safe
#print axioms Descent.delayed_upgrade
#print axioms Descent.first_two
#print axioms Descent.late_descent
#print axioms Descent.single_descent
#print axioms Descent.last_odd
#print axioms Descent.early_only
#print axioms Descent.top_iff
#print axioms Descent.top_delay
#print axioms ManyRise.small_hit
#print axioms Descent.hit_iff
