import DBase

/-! Exact bounds and a parity test on a single shortcut trajectory. -/
namespace Descent
open Collatz Cycles

/-- Charge an odd step by the maximum allowed by the lower bound m.
    The final state need not satisfy that lower bound. -/
theorem prefix_bound (x m n : ℕ) (floor : ∀ i < n, m ≤ T₁^[i] x) :
    2^n * m^oddCount x n * T₁^[n] x ≤ (3*m+1)^oddCount x n * x := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    have prev := ih (fun i hi => floor i (by omega))
    have step := floor n (by omega)
    rw [oddCount_succ,Function.iterate_succ_apply',Nat.pow_succ]
    generalize T₁^[n] x = y at prev step ⊢
    by_cases even : y%2 = 0
    · have eq : 2 * T₁ y = y := by unfold T₁; rw [if_pos even]; omega
      rw [even,Nat.add_zero,Nat.mul_right_comm (2^n) 2, Nat.mul_assoc _ 2, eq]
      exact prev
    · have eq : 2 * T₁ y = 3*y+1 := by unfold T₁; rw [if_neg even]; omega
      have comp : m*(3*y+1) ≤ y*(3*m+1) := by
        rw [Nat.mul_add,Nat.mul_add y, Nat.mul_one,Nat.mul_one, Nat.mul_left_comm m 3,
          Nat.mul_left_comm y 3, Nat.mul_comm m y]
        exact Nat.add_le_add_left step _
      rw [show y%2 = 1 by omega, Nat.pow_succ, Nat.pow_succ]
      calc
        _ = 2^n*m^oddCount x n*(m*(2*T₁ y)) := by ring
        _ ≤ 2^n*m^oddCount x n*(y*(3*m+1)) := by
          rw [eq]; exact Nat.mul_le_mul_left _ comp
        _ = 2^n*m^oddCount x n*y*(3*m+1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (3*m+1)^oddCount x n*x*(3*m+1) := Nat.mul_le_mul_right _ prev
        _ = _ := Nat.mul_right_comm _ _ _

private theorem pad {u v w m k r : ℕ} (h : u*m^k*v ≤ (3*m+1)^k*w)
    (hkr : k ≤ r) : u*m^r*v ≤ (3*m+1)^r*w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkr
  rw [Nat.pow_add,Nat.pow_add]
  calc
    _ = u*m^k*v*m^d := by ring
    _ ≤ (3*m+1)^k*w*(3*m+1)^d :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
    _ = _ := Nat.mul_right_comm _ _ _

/-- A strict multiplicative deficit forces an actual descent, possibly
    before the final date. -/
theorem drop_of_deficit {x m n : ℕ} (hx : 0 < x) (hm : m ≤ x)
    (gap : (3*m+1)^oddCount x n < 2^n*m^oddCount x n) :
    ∃ i ≤ n, T₁^[i] x < x := by
  by_contra! h
  have upper := prefix_bound x m n (fun i hi => hm.trans (h i hi.le))
  have lower := Nat.mul_le_mul_left (2^n * m^oddCount x n) (h n le_rfl)
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right gap hx)) (lower.trans upper)

/-- A rational odd proportion with a certified power gap suffices. -/
theorem drop_of_ratio {x m p q n : ℕ} (hx : 0 < x) (hm : m ≤ x) (hn : 0 < n)
    (cert : (3*m+1)^p < 2^q*m^p) (hk : q*oddCount x n ≤ p*n) :
    ∃ i ≤ n, T₁^[i] x < x := by
  apply drop_of_deficit hx hm
  by_contra! bad
  have h := Nat.pow_le_pow_left bad q
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm (oddCount x n) q] at h
  have b := pad (v := 1) (w := 1) (by simpa only [Nat.mul_one] using h :
    2^(n*q)*m^(q*oddCount x n)*1 ≤ (3*m+1)^(q*oddCount x n)*1) hk
  rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm n q, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul,
    ← Nat.mul_pow] at b
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left cert hn.ne')) b

set_option exponentiation.threshold 500 in
theorem drop_by_count {x n : ℕ} (hx : 36000 ≤ x) (hn : 0 < n)
    (hk : 401*oddCount x n ≤ 253*n) :
    ∃ i ≤ n, T₁^[i] x < x :=
  drop_of_ratio (by omega) hx hn (by decide +kernel) hk

/-- Once the loop begins, the odd count differs from half the total length
    by at most a constant depending on the entry date. -/
theorem count_after_hit {x i : ℕ} (hit : T₁^[i] x = 1) (n : ℕ) (hin : i ≤ n) :
    2*oddCount x n ≤ n+i+1 := by
  have base : oddCount x i ≤ i := by
    clear hit hin
    induction i with
    | zero => simp [oddCount]
    | succ i ih => rw [oddCount_succ]; omega
  suffices (T₁^[n] x = 1 ∨ T₁^[n] x = 2) ∧ 2*oddCount x n + 1 ≤ n+i+T₁^[n] x by omega
  induction n, hin using Nat.le_induction with
  | base => omega
  | succ n _ ih =>
    rw [oddCount_succ, Function.iterate_succ_apply']
    rcases ih with ⟨h|h, bound⟩
    · rw [h,show T₁ 1 = 2 by rfl]
      omega
    · rw [h,show T₁ 2 = 1 by rfl]
      omega

private theorem gain (j : ℕ) :
    108001^(3*j)*2^(j/5) ≤ 2^(5*j)*36000^(3*j) := by
  apply (Nat.pow_le_pow_iff_left (n := 5) (by decide)).mp
  rw [Nat.mul_pow,← Nat.pow_mul 2, Nat.mul_pow]
  calc
    _ ≤ (108001^(3*j))^5 * 2^j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self j 5))
    _ = (108001^15*2)^j := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul 108001,show 3*j*5 = 15*j by omega]
    _ ≤ (2^25 * 36000^15)^j := Nat.pow_le_pow_left (by decide +kernel) _
    _ = _ := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul 36000,← Nat.pow_mul 2 (5*j),
        ← Nat.pow_mul 36000 (3*j), show 5*j*5 = 25*j by omega, show 3*j*5 = 15*j by omega]

theorem hit_by_count (x : ℕ) (hx : 0 < x) :
    ReachesOne x ↔ ∃ j : ℕ, x < 36000 * 2^(j/5) ∧ oddCount x (5*j) ≤ 3*j := by
  constructor
  · intro hits
    obtain ⟨i,hi⟩ := (hit_iff x).mp hits
    let j := 5*(x+i+1)
    have h : x < 2^(j/5) := (show x < j/5 by unfold j; omega).trans Nat.lt_two_pow_self
    have b := count_after_hit hi (5*j) (by unfold j; omega)
    exact ⟨j,by omega,by unfold j at *; omega⟩
  · rintro ⟨j,hxj,hk⟩
    by_contra miss
    have low := large hx miss
    have a := prefix_bound x 36000 (5*j) (fun i _ => low i)
    have b := pad ((Nat.mul_le_mul_left _ (low (5*j))).trans a) hk
    have c := Nat.mul_lt_mul_of_pos_left hxj (show 0 < (3*36000+1)^(3*j) by positivity)
    rw [Nat.mul_left_comm,Nat.mul_comm 36000] at c
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ (gain j))) (b.trans_lt c)

end Descent
