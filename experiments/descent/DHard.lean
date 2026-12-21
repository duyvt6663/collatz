import DSmaller

/-! Actual positive trajectories with a certified eventual descent but no
    smaller merging start with a bounded excess of odd inputs on the climb. -/
namespace Descent
open Collatz Cycles

private theorem residue_solve {a b : ℕ} (h : a.Coprime b) (v : ℕ) :
    ∃ u, a*u ≡ v [MOD b] := by
  obtain ⟨w,hw,hv⟩ := Nat.chineseRemainder h 0 v
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hw
  exact ⟨u,hv⟩

private theorem simultaneous (a e : ℕ) (ha : 16 ≤ a) :
    ∃ u : ℕ, 0 < u ∧ u < 2^a*3^e ∧ 2^a*u ≡ 2 [MOD 3^e] ∧ 3^a*u ≡ 1 [MOD 2^a] := by
  have co := (show Nat.Coprime 2 3 by decide).pow a e
  obtain ⟨r,hr⟩ := residue_solve co 2
  obtain ⟨s,hs⟩ := residue_solve ((show Nat.Coprime 3 2 by decide).pow a a) 1
  let u := Nat.chineseRemainder co s r
  have hu : 3^a*u.val ≡ 1 [MOD 2^a] := (u.property.1.mul_left (3^a)).trans hs
  have hp : 0 < u.val := by
    by_contra! h
    have h' : 1 < (2:ℕ)^a :=
      lt_of_lt_of_le (by decide : 1 < (2:ℕ)^16) (Nat.pow_le_pow_right (by decide) ha)
    unfold Nat.ModEq at hu
    rw [show u.val = 0 by omega, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt h'] at hu
    omega
  exact ⟨u.val,hp,Nat.chineseRemainder_lt_mul co s r (by positivity) (by positivity),
    (u.property.2.mul_left (2^a)).trans hr,hu⟩

private theorem climb (a u : ℕ) (hu : 0 < u) :
    (∀ i ≤ a, T₁^[i] (2^a*u-1) + 1 = 2^(a-i)*(3^i*u)) ∧
    ∀ i < a, T₁^[i] (2^a*u-1) < T₁^[i+1] (2^a*u-1) := by
  induction a generalizing u with
  | zero =>
    simp
    omega
  | succ a ih =>
    have hp : 0 < 2^a*u := by positivity
    have step : T₁ (2^(a+1)*u-1) = 2^a*(3*u)-1 := by
      rw [pow_succ', Nat.mul_assoc]
      unfold T₁
      rw [if_neg (by omega), Nat.mul_left_comm (2^a) 3 u]
      omega
    obtain ⟨top,rise⟩ := ih (3*u) (by omega)
    constructor
    · intro i hi
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply, Nat.sub_add_cancel (show 1 ≤ 2^(a+1)*u from Nat.mul_pos (by positivity) hu), Nat.sub_zero,
          pow_zero, Nat.one_mul]
      | succ i =>
        rw [Function.iterate_succ_apply, step, top i (by omega), Nat.succ_sub_succ,
          pow_succ 3, Nat.mul_assoc]
    · intro i hi
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply, Function.iterate_one, step, pow_succ',
          Nat.mul_assoc, Nat.mul_left_comm (2^a)]
        omega
      | succ i =>
        rw [Function.iterate_succ_apply _ i, Function.iterate_succ_apply _ (i+1), step]
        exact rise i (by omega)

private theorem fall (a q : ℕ) : T₁^[a] (2^a*q) = q := by
  induction a with
  | zero => simp
  | succ a ih =>
    have step : T₁ (2^(a+1)*q) = 2^a*q := by
      rw [pow_succ', Nat.mul_assoc]
      unfold T₁
      rw [if_pos (by omega)]
      omega
    rw [Function.iterate_succ_apply, step, ih]

private theorem drop_bound (a : ℕ) (ha : 16 ≤ a) : 3^a+2^a ≤ (2:ℕ)^a*2^a := by
  rw [← Nat.mul_pow]
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ, pow_succ 2, pow_succ (2*2)]
    omega

/-- Ternary precision and climb length are independent parameters.
    The two simultaneous congruences also guarantee a later descent. -/
theorem hard_parameters (a e : ℕ) (ha : 16 ≤ a) (he : e ≠ 0) :
    ∃ m : ℕ, 36000 ≤ m ∧ m%4 = 3 ∧ m%3 = 1 ∧ 2^a ≤ m+1 ∧ m < 4^a*3^e ∧
    (∀ i < a, T₁^[i] m < T₁^[i+1] m) ∧ T₁^[2*a] m < m ∧
    3^e ∣ m-1 ∧ ∀ i ≤ a, 2^i*(T₁^[i] m+1) = 3^i*(m+1) := by
  obtain ⟨u,hu,hsmall,h₃,h₂⟩ := simultaneous a e ha
  let m := 2^a*u-1
  have hm : m+1 = 2^a*u := Nat.sub_add_cancel (by exact Nat.mul_pos (by positivity) hu)
  have hmin : 2^a ≤ m+1 := hm.symm ▸ Nat.le_mul_of_pos_right _ hu
  have hlarge : 65536 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  have hmax : m < 4^a*3^e := by
    have h : m+1 ≤ 4^a*3^e := by
      rw [hm, show 4 = 2*2 from rfl, Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hsmall.le
    omega
  have hf : 4 ∣ m+1 := by
    rw [hm]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a)) _
  rw [← hm] at h₃
  have h3 : 3^e ∣ m-1 := by
    rw [show m-1 = m+1-2 by omega]
    exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ m+1)).mp h₃.symm
  have h3' : 3 ∣ m-1 := dvd_trans (dvd_pow_self 3 he) h3
  obtain ⟨peak,up⟩ := climb a u hu
  refine ⟨m,by omega,by omega,by omega,hmin,hmax,up,?_,h3,?_⟩
  · have ht : T₁^[a] m + 1 = 3^a*u := by
      simpa only [m, Nat.sub_self, pow_zero, Nat.one_mul] using peak a le_rfl
    rw [← ht] at h₂
    have hd : 2^a ∣ T₁^[a] m := by
      simpa only [Nat.add_sub_cancel] using
        (Nat.modEq_iff_dvd' (by omega : 1 ≤ T₁^[a] m+1)).mp h₂.symm
    obtain ⟨q,hq⟩ := hd
    rw [two_mul, Function.iterate_add_apply, hq, fall]
    have h := Nat.mul_le_mul_right u (drop_bound a ha)
    rw [Nat.add_mul, Nat.mul_assoc, ← hm, Nat.mul_add, Nat.mul_one] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
    omega
  · intro i hi
    change 2^i*(T₁^[i] (2^a*u-1)+1) = 3^i*(m+1)
    rw [peak i hi, hm, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi,
      Nat.mul_left_comm]

/-- The smaller path may use arbitrarily many steps, but meeting the
    initial climb requires strictly more than a additional odd inputs. -/
theorem hard_family (a : ℕ) (ha : 16 ≤ a) :
    ∃ m : ℕ, 36000 ≤ m ∧ m%4 = 3 ∧ m%3 = 1 ∧ 2^a ≤ m+1 ∧ m < 12^a ∧
    (∀ i < a, T₁^[i] m < T₁^[i+1] m) ∧ T₁^[2*a] m < m ∧
    ∀ y i j : ℕ, y < m → i ≤ a → T₁^[j] y = T₁^[i] m → i+a < oddCount y j := by
  obtain ⟨m,hm,h4,h3,lb,ub,rise,drop,hdiv,climb⟩ := hard_parameters a a ha (by omega)
  rw [← Nat.mul_pow] at ub
  exact ⟨m,hm,h4,h3,lb,ub,rise,drop,
    fun _ i _ hy hi meet => odd_excess (by omega) hdiv (climb i hi) hy meet⟩

end Descent
