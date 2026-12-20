import Collatz.Escape.Components

/-!
# A single start that wins against every duration

The W99 reduction follows by maximizing the limiting score. A positive
maximum is attained in a finite interval, since the score is at most
the reciprocal of the start. Removing a prefix then compares its slope
to every path arriving at the same state, even at another date.
-/

namespace Collatz.Escape
open Cycles Filter Finset

/-- A positive start of globally maximal, positive limiting score. -/
def strongest (x : ℕ) : Prop :=
  0 < x ∧ 0 < limitScore x ∧ ∀ y : ℕ, limitScore y ≤ limitScore x

theorem limitScore_bound (x : ℕ) : limitScore x ≤ 1 / (x:ℝ) :=
  le_of_tendsto (score_limit x) (Eventually.of_forall (score_bound x))

/-- A single unbounded orbit suffices for the existence of a global maximizer. -/
theorem strongest_exists {u : ℕ} (hu : 0 < u) (he : ¬BoundedPath u) :
    ∃ x, strongest x := by
  have hp := (limitScore_pos hu).mpr he
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / limitScore u)
  obtain ⟨x,_,hx⟩ := exists_max_image (range (B+u+1)) limitScore
    ⟨u, mem_range.mpr (by omega)⟩
  have hux := hx u (mem_range.mpr (by omega))
  have hx0 := hp.trans_le hux
  refine ⟨x, ?_, hx0, fun y => ?_⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    simpa using hx0.trans_le (limitScore_bound 0)
  · by_cases hy : y < B+u+1
    · exact hx y (mem_range.mpr hy)
    have hyp : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
    have h : 1 / limitScore u < (y:ℝ) :=
      hB.trans_le (by exact_mod_cast (show B ≤ y by omega))
    refine (limitScore_bound y).trans (le_trans ?_ hux)
    rw [div_le_iff₀ hyp, mul_comm]
    exact ((div_lt_iff₀ hp).mp h).le

theorem strongest_unbounded {x : ℕ} (hw : strongest x) : ¬BoundedPath x :=
  (limitScore_pos hw.1).mp hw.2.1

/-- We can also break every equal-date tie by taking the least start. -/
theorem strongest_canon_exists {u : ℕ} (hu : 0 < u) (he : ¬BoundedPath u) :
    ∃ x, strongest x ∧ ∀ n, canon x n := by
  obtain ⟨y,hy⟩ := strongest_exists hu he
  obtain ⟨x,hx,hm⟩ := (class_unique hy.1 (strongest_unbounded hy)).exists
  obtain ⟨hp,hc,he'⟩ := atom_pos.mp hx
  have h : limitScore y ≤ atom x := (class_max hx).2 ⟨y,hy.1,hm,rfl⟩
  rw [atom, if_pos ⟨hp,hc⟩] at h
  exact ⟨x,⟨hp,(limitScore_pos hp).mpr he',fun z => (hy.2.2 z).trans h⟩,hc⟩

/-- Comparison of slopes after clearing denominators. The durations can differ. -/
theorem strongest_compare {x y n m : ℕ} (hw : strongest x) (hy : 0 < y)
    (h : T₁^[m] y = T₁^[n] x) :
    3^oddCount y m * 2^n ≤ 3^oddCount x n * 2^m := by
  have hp : 0 < limitScore (T₁^[n] x) := by
    have e := hw.2.1
    rw [score_shift_iterate hw.1 n] at e
    exact pos_of_mul_pos_right e (by positivity)
  have e := hw.2.2 y
  rw [score_shift_iterate hy m, score_shift_iterate hw.1 n, h,
    mul_le_mul_iff_left₀ hp, div_le_div_iff₀ (by positivity) (by positivity)] at e
  exact_mod_cast e

theorem clock_le {a b n m : ℕ} (e : 3^a * 2^n = 3^b * 2^m) : n ≤ m := by
  have hc : Nat.Coprime (2^n) (3^b) :=
    ((show Nat.Coprime 2 3 by decide).pow_left n).pow_right b
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
  apply hc.dvd_of_dvd_mul_left
  rw [← e]
  exact Nat.dvd_mul_left _ _

/-- Equality of slopes forces equal arrival times. -/
theorem strongest_strict {x y n m : ℕ} (hw : strongest x) (hy : 0 < y)
    (h : T₁^[m] y = T₁^[n] x) (hne : m ≠ n) :
    3^oddCount y m * 2^n < 3^oddCount x n * 2^m :=
  lt_of_le_of_ne (strongest_compare hw hy h) fun e =>
    hne (le_antisymm (clock_le e.symm) (clock_le e))

/-- Every nonempty prefix strictly beats the empty competitor. -/
theorem strongest_prefix {x n : ℕ} (hw : strongest x) (hn : 0 < n) :
    2^n < 3^oddCount x n := by
  simpa [oddCount] using
    strongest_strict (m := 0) hw (iterate_T₁_pos hw.1 n) rfl hn.ne

/-- At equal duration no competitor can have more odd inputs. -/
theorem strongest_count {x y n : ℕ} (hw : strongest x) (hy : 0 < y)
    (h : T₁^[n] y = T₁^[n] x) : oddCount y n ≤ oddCount x n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℕ)^n)).mp
    (strongest_compare hw hy h)

/-- The strict prefix condition alone rules out every bounded orbit. -/
theorem unbounded_of_fast {x : ℕ} (hx : 0 < x)
    (fast : ∀ n : ℕ, 0 < n → 2^n < 3^oddCount x n) : ¬BoundedPath x := by
  rintro ⟨B,hB⟩
  have bp : 0 < B := hx.trans_le (hB 0)
  have hh : 1 / (B:ℝ) ≤ 0 := by
    apply ge_of_tendsto (score_zero_of_bounded hx ⟨B,hB⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
    rw [score_eq hx n]
    refine (one_div_le_one_div_of_le hp (by exact_mod_cast hB n)).trans ?_
    rw [div_le_div_iff₀ hp (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (fast n hn).le) hp.le
  exact (not_le_of_gt (by positivity : (0:ℝ) < 1 / (B:ℝ))) hh

/-- Existence of an unbounded path is equivalent to existence of a start
that strictly beats slope one at every positive duration. -/
theorem fast_iff_escape :
    (∃ x : ℕ, 0 < x ∧ ∀ n : ℕ, 0 < n → 2^n < 3^oddCount x n) ↔ ¬NoDivergentOrbits := by
  rw [bounded_iff]
  constructor
  · rintro ⟨x,hx,hf⟩ h
    exact unbounded_of_fast hx hf (h x hx)
  · intro h
    obtain ⟨u,hu⟩ := not_forall.mp h
    obtain ⟨hp,he⟩ := Classical.not_imp.mp hu
    obtain ⟨x,hw⟩ := strongest_exists hp he
    exact ⟨x,hw.1,fun _ hn => strongest_prefix hw hn⟩

end Collatz.Escape
