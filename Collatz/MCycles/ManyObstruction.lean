import Collatz.MCycles.ManyBounds

/-! Test the limits of the arithmetic constraints. These examples are
    integers that satisfy all the estimates. They are not candidate orbits.
    A direct check of the first rise rules out an infinite subfamily. -/
namespace ManyRise
open Collatz
set_option exponentiation.threshold 400

/-- The least exponent D with 3^K < 2^D. -/
def nextExponent (K : ℕ) := Nat.log2 (3^K) + 1

theorem least_exponent (K : ℕ) :
    3^K < 2^(nextExponent K) ∧ ∀ d < nextExponent K, 2^d ≤ 3^K := by
  unfold nextExponent
  refine ⟨Nat.lt_log2_self, fun d hd => ?_⟩
  exact (Nat.le_log2 (by positivity : (3:ℕ)^K ≠ 0)).mp (by omega)

private theorem narrow (K : ℕ) :
    0 < (nextExponent K:ℝ)*Real.log 2 - K*Real.log 3 ∧
    (nextExponent K:ℝ)*Real.log 2 - K*Real.log 3 < 1 := by
  let e := Nat.log2 (3^K)
  have hlo : (2:ℝ)^e ≤ 3^K := by
    exact_mod_cast (least_exponent K).2 e (Nat.lt_succ_self _)
  have hhi : (3:ℝ)^K < 2^(nextExponent K) := by
    exact_mod_cast (least_exponent K).1
  have l := Real.log_le_log (by positivity) hlo
  have h := Real.log_lt_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at l h
  refine ⟨sub_pos.mpr h, ?_⟩
  have hs := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
  change ((↑(e+1):ℝ)*Real.log 2 - K*Real.log 3) < 1
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [l,hs]

theorem count_le_height (t : ℕ) : t ≤ H t := by
  have h : 1000*t ≤ J t := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [J]
      omega
  unfold H
  omega

/-- Every count t at least m passes the numerical relaxation with 2t odd
    inputs as soon as m is at least the verification floor. -/
theorem obstruction (t m : ℕ) (hm : 36000 ≤ m) (ht : m ≤ t) :
    Constraints t m (2*t) (nextExponent (2*t)) := by
  let K := 2*t
  let D := nextExponent K
  have ht' : 0 < t := by omega
  have hm' : 0 < m := by omega
  have htk : t ≤ K := by unfold K; omega
  have hkd : K+t ≤ D := by
    have h : (2:ℕ)^(K+t) ≤ 3^K := by
      rw [show K+t = 3*t by unfold K; omega, show K = 2*t from rfl,
        pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (h.trans_lt (least_exponent K).1)).le
  have hh : 2^K ≤ (m+1)^H t := by
    rw [show K = 2*t from rfl, pow_mul]
    exact (Nat.pow_le_pow_left (by omega : 2^2 ≤ m+1) _).trans
      (Nat.pow_le_pow_right (by omega) (count_le_height t))
  have hs : 2^(K/H t) ≤ m+1 := by
    apply (Nat.pow_le_pow_iff_left (n := H t) (H_pos ht').ne').mp
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans hh
  obtain ⟨lo,hi⟩ := narrow K
  have hu : (D:ℝ)*Real.log 2 - K*Real.log 3 < (t:ℝ)/m := by
    apply hi.trans_le
    exact (one_le_div (by exact_mod_cast hm' : (0:ℝ) < m)).mpr (by exact_mod_cast ht)
  have hd := time_bound htk (by omega) hu
  have hp := poly m t K D hm' (by omega) (by omega) hd.le (by rwa [abs_of_pos lo])
  have hk : K < oddCap t := bounded m t K (H t) ht' (H_pos ht') (H_le t) hp hs
  have hb : m < minCap t := hp.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk.le) _))
  obtain ⟨gt,gap⟩ := integral_gap hm' lo hu
  exact ⟨ht',hm,htk,hkd,hd,hh,hs,gt,gap,lo,hu,hp,hk,hb⟩

/-- Any nontrivial return starting at a least minimum needs m ≡ 3 mod 4.
    Otherwise the first rise has length one and the next fall goes below m. -/
theorem least_residue {m t K D : ℕ} (c : Chain m t m m K D) (ht : 0 < t) (hm : 1 < m) :
    m % 4 = 3 := by
  have ho := first_odd c ht
  by_contra h
  have he : T₁^[1] m % 2 = 0 := by
    rw [Function.iterate_one]
    unfold T₁
    rw [if_neg (by omega)]
    omega
  cases c with
  | nil => omega
  | @cons _ y _ a b s k d _ leg rest =>
    have hy : m ≤ y := by
      cases rest with
      | nil => exact le_rfl
      | cons hl _ _ => exact hl
    have ha : a = 1 := by
      have := leg.up
      by_contra hne
      have := leg.odds 1 (by omega)
      omega
    subst a
    have hd := leg.down
    have hstep := Nat.mul_le_mul (show 4 ≤ 2^(1+b) from
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ 1+b)) hy
    have hval := leg.affine
    omega

/-- Arbitrarily large odd minima, even coprime to 3, can pass the estimates
    while failing the very first leg of every proposed closed chain. -/
theorem false_positives (n : ℕ) (hn : 3000 ≤ n) :
    let m := 12*n+1
    Constraints m m (2*m) (nextExponent (2*m)) ∧ m%2 = 1 ∧ m%3 = 1 ∧
      ∀ t K D, 0 < t → ¬ Chain m t m m K D := by
  dsimp
  refine ⟨obstruction _ _ (by omega) le_rfl, by omega, by omega, ?_⟩
  intro t K D ht c
  have := least_residue c ht (by omega)
  omega

end ManyRise
