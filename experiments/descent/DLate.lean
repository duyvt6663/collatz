import DCount
import DEscape

/-! Parity deficits on late intervals, allowing an arbitrary earlier history. -/
namespace Descent
open Collatz Cycles

/-- Clear the denominator q of a proposed bound on the odd proportion. -/
private theorem lift_count {x m n k p q : ℕ}
    (bound : 2^n*m^k*m ≤ (3*m+1)^k*x) (hk : q*k ≤ p*n) :
    (2^q*m^p)^n*m^q ≤ ((3*m+1)^p)^n*x^q := by
  have h := Nat.pow_le_pow_left bound q
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h
  rw [Nat.mul_comm n q, Nat.mul_comm k q] at h
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hk
  rw [he,Nat.pow_add,Nat.pow_add]
  calc
    _ = 2^(q*n)*m^(q*k)*m^q*m^e := by ring
    _ ≤ (3*m+1)^(q*k)*x^q*(3*m+1)^e :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
    _ = _ := Nat.mul_right_comm _ _ _

private theorem force {a b x m n q g : ℕ} (ha : 0 < a) (hq : 0 < q) (hg : 0 < g)
    (bound : b^n*m^q ≤ a^n*x^q) (gain : 2*a^g ≤ b^g) : m*2^(n/(q*g)) ≤ x := by
  have h := Nat.pow_le_pow_left bound g
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul b, ← Nat.pow_mul a,
    Nat.mul_comm n g, Nat.pow_mul b, Nat.pow_mul a] at h
  have h' := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gain n)).trans h
  rw [Nat.mul_pow, Nat.mul_comm (2^n), Nat.mul_assoc] at h'
  have basic := Nat.le_of_mul_le_mul_left h' (Nat.pow_pos (Nat.pow_pos ha))
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hq hg).ne').mp
  rw [Nat.mul_pow, ← Nat.pow_mul 2, Nat.pow_mul m, Nat.pow_mul x, Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.div_mul_le_self n (q*g)))).trans basic

/-- On a trajectory that never reaches 1, a balanced final three quarters
    of a prefix imposes a lower bound on the starting value. -/
private theorem late_bound {x n : ℕ} (low : ∀ i ≤ 8*n, 36000 ≤ T₁^[i] x)
    (hk : oddCount (T₁^[2*n] x) (6*n) ≤ 3*n) : 36000*2^(n/14) ≤ x := by
  have hpre (i : ℕ) : oddCount x i ≤ i := by
    induction i with
    | zero => simp [oddCount]
    | succ i ih => rw [oddCount_succ]; omega
  have htotal : 8*oddCount x (8*n) ≤ 5*(8*n) := by
    rw [show 8*n = 2*n+6*n by omega, odd_add]
    have := hpre (2*n)
    omega
  have h := prefix_bound x 36000 (8*n) (fun i hi => low i hi.le)
  have b := lift_count ((Nat.mul_le_mul_left _ (low (8*n) le_rfl)).trans h) htotal
  have low := force (g := 14) (by positivity) (by decide) (by decide) b (by decide +kernel)
  rwa [show 8*n/(8*14) = n/14 by omega] at low

/-- The local parity test forces a visit below 36000 by the final date.
    In particular it forces an actual drop if x is at least 36000. -/
theorem small_by_late {x n : ℕ} (h : x < 36000*2^(n/14))
    (hk : oddCount (T₁^[2*n] x) (6*n) ≤ 3*n) : ∃ i ≤ 8*n, T₁^[i] x < 36000 := by
  by_contra! low
  exact (not_lt_of_ge (late_bound low hk)) h

/-- One balanced late interval, independent of all earlier parity choices,
    suffices to certify that x reaches 1. -/
theorem late_iff (x : ℕ) (hx : 0 < x) :
    ReachesOne x ↔ ∃ n : ℕ, x < 36000*2^(n/14) ∧ oddCount (T₁^[2*n] x) (6*n) ≤ 3*n := by
  constructor
  · intro hit
    obtain ⟨i,hi⟩ := (hit_iff x).mp hit
    let n := 14*(x+i+1)
    have h : x < 2^(n/14) := (show x < n/14 by unfold n; omega).trans Nat.lt_two_pow_self
    refine ⟨n,by omega,?_⟩
    have hn : i ≤ 2*n := by unfold n; omega
    have tail : T₁^[2*n] x = 1 ∨ T₁^[2*n] x = 2 := by
      have hh := (iterate_T₁_one_two (2*n-i)).1
      rw [← hi,← Function.iterate_add_apply,Nat.sub_add_cancel hn,hi] at hh
      exact hh
    generalize T₁^[2*n] x = y at tail ⊢
    have aux (j : ℕ) : oddCount y (2*j) = j := by
      induction j with
      | zero => simp [oddCount]
      | succ j ih =>
        have pair : T₁^[2*j] y = 1 ∨ T₁^[2*j] y = 2 := by
          rcases tail with rfl | rfl
          · exact (iterate_T₁_one_two _).1
          · exact (iterate_T₁_one_two _).2
        rw [show 2*(j+1) = 2*j+1+1 by omega, oddCount_succ,oddCount_succ,
          Function.iterate_succ_apply', ih]
        rcases pair with e|e
        · rw [e, show T₁ 1 = 2 by rfl]
        · rw [e, show T₁ 2 = 1 by rfl]
    rw [show 6*n = 2*(3*n) by omega, aux]
  · rintro ⟨n,hx',hk⟩
    by_contra miss
    obtain ⟨i,_,hi⟩ := small_by_late hx' hk
    exact (not_lt_of_ge (large hx miss i)) hi

/-- Bernoulli's inequality with natural numbers only. -/
private theorem double {a b d : ℕ} (ha : 0 < a) (h : (d+1)*a ≤ d*b) :
    2*a^d ≤ b^d := by
  have le : a ≤ b := by
    by_contra! hb
    have := Nat.mul_le_mul_left d hb.le
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  have add : a ≤ d*c := by rw [Nat.succ_mul,Nat.mul_add] at h; omega
  have grow (n : ℕ) : a^n*(a+n*c) ≤ (a+c)^n*a := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (a^n*(a+n*c))*a + a^n*(a*c) := by ring
        _ ≤ ((a+c)^n*a)*a + (a+c)^n*(a*c) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (by omega) _))
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = a^d*(a+a) := by ring
    _ ≤ a^d*(a+d*c) := Nat.mul_le_mul_left _ (Nat.add_le_add_left add _)
    _ ≤ _ := grow d

set_option exponentiation.threshold 500 in
private theorem sharp_gain :
    2 * ((3*36000+1)^253)^1302 ≤ (2^401*36000^253)^1302 :=
  double (by positivity) (by decide +kernel)

/-- At the sharper rational threshold 253/401, the interval can start
    anywhere. The offset and the starting bit length determine the
    sufficient interval length. -/
theorem hit_by_window {x i L b : ℕ} (hx : 0 < x) (hb : x < 36000*2^b)
    (hlen : 522102*(i+b) ≤ L) (hk : 401*oddCount (T₁^[i] x) L ≤ 253*L) : ReachesOne x := by
  by_contra miss
  have low := large (iterate_T₁_pos hx i) (miss_next miss i)
  have h := prefix_bound (T₁^[i] x) 36000 L (fun j _ => low j)
  have bound := lift_count ((Nat.mul_le_mul_left _ (low L)).trans h) hk
  have start := force (g := 1302) (by positivity) (by decide) (by decide) bound sharp_gain
  have upper (n : ℕ) : T₁^[n] x ≤ 2^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.pow_succ',Nat.mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_left _ ih)
      generalize T₁^[n] x = y
      unfold T₁
      split_ifs <;> omega
  exact (Nat.lt_irrefl (T₁^[i] x)) (calc
    _ ≤ 2^i*x := upper i
    _ < 2^i*(36000*2^b) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = 36000*2^(i+b) := by rw [Nat.mul_left_comm, Nat.pow_add]
    _ ≤ 36000*2^(L/(401*1302)) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := start)

end Descent
