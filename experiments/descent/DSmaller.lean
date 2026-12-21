import Collatz.Cycles

/-! If m has an initial climb of length a and m ≡ 1 modulo 3^a, a smaller
    path meeting the climb must spend more than a extra odd inputs.
    There is no restriction on the date of the smaller path. -/
namespace Descent
open Collatz Cycles

private theorem oc_add (x i j : ℕ) :
    oddCount x (i+j) = oddCount x i + oddCount (T₁^[i] x) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount_succ, ih, oddCount_succ,
      ← Function.iterate_add_apply, Nat.add_comm j i, Nat.add_assoc]

private theorem oc_first (x k : ℕ) :
    oddCount x (k+1) = x%2 + oddCount (T₁ x) k := by
  rw [Nat.add_comm, oc_add]
  simp [oddCount]

private theorem growth (x k : ℕ) :
    oddCount x k ≤ k ∧ 3^(oddCount x k)*x ≤ 2^k*T₁^[k] x ∧
    2^k*(T₁^[k] x+1) ≤ 3^(oddCount x k)*x + 3^k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    obtain ⟨hc,hl,hu⟩ := ih
    rw [oddCount_succ, Function.iterate_succ_apply', pow_succ 2, pow_succ 3 k]
    generalize T₁^[k] x = v at *
    rw [Nat.mul_assoc (2^k) 2, Nat.mul_assoc (2^k) 2]
    rw [Nat.mul_add (2^k) v, Nat.mul_one] at hu
    rcases Nat.mod_two_eq_zero_or_one v with he|ho
    · have he' : 2*T₁ v = v := by rw [T₁_even he]; omega
      rw [he, Nat.add_zero, Nat.mul_add 2, he', Nat.mul_add]
      have hpow : 2^k ≤ (3:ℕ)^k := Nat.pow_le_pow_left (by decide) _
      omega
    · have ho' : 2*T₁ v = 3*v+1 := by rw [T₁_odd ho]; omega
      rw [ho, pow_succ, Nat.mul_add 2, ho', Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm (2^k) 3, Nat.mul_add, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm (2^k) 3, Nat.mul_right_comm _ 3 x]
      have h : 0 < (2:ℕ)^k := by positivity
      omega

private theorem bucket (x k b : ℕ) (h : x < 2^k*b) :
    T₁^[k] x < 3^(oddCount x k)*b := by
  induction k generalizing x b with
  | zero => simpa [oddCount] using h
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc] at h
    rw [Function.iterate_succ_apply, oc_first]
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · rw [he, Nat.zero_add]
      apply ih
      rw [T₁_even he]
      omega
    · rw [ho, Nat.add_comm 1, pow_succ, Nat.mul_assoc]
      apply ih
      rw [T₁_odd ho, Nat.mul_left_comm (2^k) 3]
      omega

private theorem translate (z k b : ℕ) :
    oddCount (2^k*b+z) k = oddCount z k ∧
    T₁^[k] (2^k*b+z) = 3^(oddCount z k)*b + T₁^[k] z := by
  induction k generalizing z b with
  | zero => simp [oddCount]
  | succ k ih =>
    have parity : (2^(k+1)*b+z)%2 = z%2 := by rw [pow_succ', Nat.mul_assoc]; omega
    have step : T₁ (2^(k+1)*b+z) = 2^k*(3^(z%2)*b) + T₁ z := by
      unfold T₁
      rw [parity, pow_succ', Nat.mul_assoc 2]
      rcases Nat.mod_two_eq_zero_or_one z with he|ho
      · simp only [he, if_true, pow_zero, Nat.one_mul]
        omega
      · rw [ho, pow_one, Nat.mul_left_comm (2^k) 3, if_neg (by decide), if_neg (by decide)]
        omega
    rw [oc_first, oc_first z, Function.iterate_succ_apply,
      Function.iterate_succ_apply _ k z, parity, step]
    obtain ⟨h₁,h₂⟩ := ih (T₁ z) (3^(z%2)*b)
    rw [h₁,h₂,Nat.add_comm (z%2), pow_add, Nat.mul_assoc]
    exact ⟨rfl,rfl⟩


private theorem compare_bucket (m y k p b : ℕ) (hm : 1 ≤ m) (hp : 0 < p)
    (hb : 3^(oddCount y k)*b = p*(m-1))
    (h₁ : p*m ≤ T₁^[k] y) (h₂ : T₁^[k] y < p*(m+1)) : m ≤ y := by
  have eq : p*m = 3^(oddCount y k)*b+p := by
    rw [hb, ← Nat.mul_succ, show (m-1).succ = m by omega]
  rw [Nat.mul_succ, eq] at h₂
  rw [eq] at h₁
  have hlo : 2^k*b ≤ y := by
    by_contra! h
    have := bucket y k b h
    omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hlo
  obtain ⟨hc,ht⟩ := translate z k b
  rw [hc, ht] at h₁ h₂
  rw [hc] at hb eq
  have zp : 1 ≤ z := by
    by_contra! h
    have hz : T₁^[k] 0 = 0 := Function.iterate_fixed (show T₁ 0 = 0 by rfl) k
    rw [show z = 0 by omega, hz] at h₁
    omega
  have hy : T₁^[k] z ≤ p*z := by
    by_cases h : z=1
    · subst z
      rw [Nat.mul_one]
      have := (iterate_T₁_one_two k).1
      omega
    · have := Nat.mul_le_mul_left p (show 2 ≤ z by omega)
      omega
  have bound : 3^(oddCount z k) ≤ 2^k*p := by
    apply Nat.le_of_mul_le_mul_right _ zp
    rw [Nat.mul_assoc]
    exact (growth z k).2.1.trans (Nat.mul_le_mul_left _ hy)
  have pred : m-1 ≤ 2^k*b := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← hb, Nat.mul_left_comm p, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  omega

private theorem matched_window (m i w : ℕ)
    (hi : 2^i*(T₁^[i] m+1) = 3^i*(m+1))
    (h : T₁^[i] w = T₁^[i] m) :
    3^(i-oddCount w i)*m ≤ w ∧ w < 3^(i-oddCount w i)*(m+1) := by
  obtain ⟨hc,hl,hu⟩ := growth w i
  rw [h,hi,Nat.mul_succ] at hu
  rw [h] at hl
  have hp : 0 < (3:ℕ)^(oddCount w i) := by positivity
  have h2 : 0 < (2:ℕ)^i := by positivity
  rw [Nat.mul_succ (2^i)] at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hc]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := 3^(oddCount w i))
    rw [← Nat.mul_assoc _ _ (m+1), ← pow_add, Nat.add_sub_of_le hc]
    omega

/-- An arbitrarily long initial rise can also exclude smaller paths that
    are allowed an arbitrary number of even inputs. -/
theorem odd_excess {m y a i j : ℕ} (hm : 1 ≤ m) (hc : 3^a ∣ m-1)
    (hi : 2^i*(T₁^[i] m+1) = 3^i*(m+1)) (hy : y < m)
    (meet : T₁^[j] y = T₁^[i] m) : i+a < oddCount y j := by
  by_contra! small
  by_cases hji : j ≤ i
  · obtain ⟨c,_,u⟩ := growth y j
    have step : 2^j*(T₁^[j] y+1) ≤ 3^j*(y+1) := by
      rw [Nat.mul_succ (3^j)]
      exact u.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0 < (3:ℕ)) c)) _)
    rw [meet] at step
    have cmp : 3^i*(m+1) ≤ 3^i*(y+1) := by
      rw [← hi]
      calc
        _ = 2^(i-j)*(2^j*(T₁^[i] m+1)) := by rw [← Nat.mul_assoc, Nat.pow_sub_mul_pow _ hji]
        _ ≤ 3^(i-j)*(3^j*(y+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) step
        _ = 3^i*(y+1) := by rw [← Nat.mul_assoc, Nat.pow_sub_mul_pow _ hji]
    have := Nat.le_of_mul_le_mul_left cmp (by positivity)
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have hj : j = k+i := by omega
  rw [hj, Nat.add_comm, Function.iterate_add_apply] at meet
  rw [hj, oc_add] at small
  let w := T₁^[k] y
  let p := 3^(i-oddCount w i)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨hlo,hhi⟩ := matched_window m i w hi meet
  have hc' : 3^(oddCount y k) ∣ p*(m-1) := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left p hc)
    unfold p w
    rw [← pow_add]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨b,hb⟩ := hc'
  exact (Nat.not_le.mpr hy) (compare_bucket m y k p b hm hp hb.symm hlo hhi)

end Descent
