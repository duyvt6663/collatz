import Collatz.Escape.Shift
import Collatz.Escape.Trajectory
import Collatz.Escape.Certificate

/-!
# Adding the time offsets of a single unbounded path

Put b(x) = limitScore x. Two potentials have a simple dynamics under T.
The quantity (4x+1)b(x) increases by b(x) exactly, and (x+1)b(x)
is nondecreasing. Along an unbounded orbit their limits are 4 and 1.
Applying the first identity also to the even ancestors of x gives a
lower bound on the total mass which uses no small exponential factor.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Finset Filter
open scoped Topology

private def potential (x : ℕ) : ℝ := (4*(x:ℝ)+1) * limitScore x

private theorem potential_step {x : ℕ} (hx : 0 < x) :
    potential (T₁ x) = potential x + limitScore x ∧
    ((x:ℝ)+1)*limitScore x ≤ ((T₁ x:ℝ)+1)*limitScore (T₁ x) := by
  unfold potential
  rw [score_shift hx]
  have hb : 0 ≤ limitScore x :=
    ge_of_tendsto (score_limit x) (Eventually.of_forall (score_nonneg x))
  by_cases he : x % 2 = 1
  · rw [if_pos he]
    have ht : 2*(T₁ x : ℝ) = 3*(x:ℝ)+1 := by
      exact_mod_cast (show 2*T₁ x = 3*x+1 by unfold T₁; split <;> omega)
    rw [show (T₁ x:ℝ) = (3*(x:ℝ)+1)/2 by linarith]
    constructor
    · ring
    · exact le_of_eq (by ring)
  · rw [if_neg he]
    have ht : 2*(T₁ x : ℝ) = x := by
      exact_mod_cast (show 2*T₁ x = x by unfold T₁; split <;> omega)
    rw [show (T₁ x:ℝ) = (x:ℝ)/2 by linarith]
    constructor
    · ring
    · linarith

private theorem partial_mass {x : ℕ} (hx : 0 < x) (n : ℕ) :
    potential (T₁^[n] x) = potential x + ∑ i ∈ range n, limitScore (T₁^[i] x) ∧
    ((x:ℝ)+1)*limitScore x ≤ ((T₁^[n] x:ℝ)+1)*limitScore (T₁^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', sum_range_succ]
    obtain ⟨e,h⟩ := potential_step (iterate_T₁_pos hx n)
    exact ⟨by rw [e, ih.1, add_assoc], ih.2.trans h⟩

/-- Each unbounded orbit has limiting corrected height at least x+1. -/
theorem height_gain {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ((x:ℝ)+1)*limitScore x ≤ 1 := by
  have ht := (shift_limit hx hu).add (trajectory_zero hx hu)
  rw [add_zero] at ht
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  simpa only [add_mul, one_mul] using (partial_mass hx n).2

/-- Sum the entire forward contribution, including the starting point. -/
theorem forward_mass {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    HasSum (fun i : ℕ => limitScore (T₁^[i] x))
      (4 - (4*(x:ℝ)+1) * limitScore x) := by
  have ht := (((shift_limit hx hu).const_mul 4).add (trajectory_zero hx hu)).sub_const (potential x)
  rw [mul_one, add_zero] at ht
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).mpr
    (ht.congr' (Eventually.of_forall fun n => ?_))
  · exact ge_of_tendsto (score_limit _) (Eventually.of_forall (score_nonneg _))
  · have h := (partial_mass hx n).1
    unfold potential at *
    dsimp
    linarith

/-- Scores of the all-even ancestors. -/
theorem lift_score {x : ℕ} (hx : 0 < x) (k : ℕ) :
    limitScore (2^k*x) = (1/2:ℝ)^k * limitScore x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ']
    have h := score_shift (show 0 < 2*(2^k*x) by positivity)
    rw [show T₁ (2*(2^k*x)) = 2^k*x by simp [T₁], if_neg (by omega), ih] at h
    linarith

/-- Include all backward offsets by starting arbitrarily far up the even chain. -/
theorem offset_mass_of_forward {x : ℕ} {C : ℝ} (hx : 0 < x) (hu : ¬BoundedPath x)
    (h : ∀ k : ℕ, 0 < 2^k*x → ¬BoundedPath (2^k*x) →
      4 - (4*((2^k*x : ℕ):ℝ)+1)*limitScore (2^k*x) ≤ C) :
    4 - 4 * (x:ℝ) * limitScore x ≤ C := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (limitScore x)
  have lim := tendsto_const_nhds (x := 4 - 4*(x:ℝ)*limitScore x) (f := atTop (α := ℕ))
  have hs := lim.sub ht
  rw [zero_mul, sub_zero] at hs
  refine le_of_tendsto hs (Eventually.of_forall fun k => ?_)
  have hp : 0 < 2^k*x := by positivity
  have hb : 0 < limitScore x := (limitScore_pos hx).mpr hu
  have he := lift_score hx k
  have hq : ¬BoundedPath (2^k*x) :=
    (limitScore_pos hp).mp (by rw [he]; positivity)
  have h := h k hp hq
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have cancel : (2:ℝ)^k * (1/2:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  refine le_trans (le_of_eq ?_) h
  have hc := congrArg (fun z : ℝ => 4*(x:ℝ)*limitScore x * z) cancel
  linarith only [hc]

/-- The whole escape mass bounds the contributions from all offsets of x. -/
theorem offset_mass {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    4 - 4 * (x:ℝ) * limitScore x ≤ ∑' z, atom z := by
  apply offset_mass_of_forward hx hu
  intro k hp hq
  rw [← (forward_mass hp hq).tsum_eq]
  exact trajectory_tsum_le hp hq

/-- The offset contribution is at least four times the reciprocal of x+1. -/
theorem component_height_le {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    4 / ((x:ℝ)+1) ≤ 4 - 4 * (x:ℝ) * limitScore x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (height_gain hx hu) (Nat.cast_nonneg (α := ℝ) x)]

/-- One escaping start would force a macroscopic contribution relative to 1/x. -/
theorem escape_lower {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    4 / ((x:ℝ)+1) ≤ ∑' z, atom z :=
  (component_height_le hx hu).trans (offset_mass hx hu)

/-- A finite sufficient test for boundedness through B. -/
theorem exclude_by_offsets {j B : ℕ} (cert : upper j < 4 / ((B:ℝ)+1)) :
    ∀ x : ℕ, 0 < x → x ≤ B → BoundedPath x := by
  intro x hx hB
  by_contra hu
  apply not_le_of_gt cert
  calc
    _ ≤ 4 / ((x:ℝ)+1) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hB 1)
    _ ≤ ∑' z, atom z := escape_lower hx hu
    _ ≤ upper j := le_of_tendsto class_formula
      ((eventually_ge_atTop (76*j)).mono fun n hn => upper_controls j n hn)

/-- Producing the finite comparisons for unbounded B is still open. -/
theorem offset_certificates_iff :
    (∀ B : ℕ, 0 < B → ∃ j : ℕ, upper j < 4 / ((B:ℝ)+1)) ↔ NoDivergentOrbits := by
  constructor
  · intro h
    apply bounded_iff.mpr
    intro x hx
    obtain ⟨j,hj⟩ := h x hx
    exact exclude_by_offsets hj x hx le_rfl
  · intro h B _
    exact ((upper_limit (Q_zero_iff.mpr h)).eventually_lt_const
      (by positivity : 0 < 4 / ((B:ℝ)+1))).exists

end Collatz.Escape
