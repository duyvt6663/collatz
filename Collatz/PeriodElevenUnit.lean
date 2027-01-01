import Collatz.PeriodEleven

/-!
# Common translations and simultaneous arrivals

A complete binary family at a common date and odd count, and a
restriction on possible competitors of no larger rank.
-/

namespace Collatz.PeriodEleven.UnitGrid
open Collatz.Affine Collatz.Cycles Finset

def link (z x : ℕ) : Prop :=
  0 < x ∧ x % 3 ≠ 0 ∧ T₁^[8] x = z ∧ oddCount x 8 = 1

instance (z x : ℕ) : Decidable (link z x) := by unfold link; infer_instance

theorem link_lift {z x : ℕ} (e : link z x) (q : ℕ) :
    link (z + 9*q) (x + 768*q) := by
  obtain ⟨hx, hu, he, ho⟩ := e
  have hc : oddCount (x+768*q) 8 = oddCount x 8 := by
    apply oddCount_eq_of_modEq
    norm_num [Nat.ModEq]
    omega
  refine ⟨by omega, by omega, ?_, hc.trans ho⟩
  rw [show x+768*q = x+2^8*(3*q) by ring, iterate_add_two_pow_mul, he, ho]
  ring

theorem two_branches {z : ℕ} (hz : z % 3 ≠ 0) :
    ∃ x y : ℕ, link z x ∧ link z y ∧ x < y := by
  have h : ∃ x y : ℕ, link (z%9) x ∧ link (z%9) y ∧ x < y := by
    have hr : z%9 = 1 ∨ z%9 = 2 ∨ z%9 = 4 ∨ z%9 = 5 ∨ z%9 = 7 ∨ z%9 = 8 := by omega
    rcases hr with h|h|h|h|h|h <;> rw [h]
    · exact ⟨80,85,by decide +kernel⟩
    · exact ⟨160,170,by decide +kernel⟩
    · exact ⟨340,341,by decide +kernel⟩
    · exact ⟨416,424,by decide +kernel⟩
    · exact ⟨592,596,by decide +kernel⟩
    · exact ⟨680,682,by decide +kernel⟩
  obtain ⟨x,y,hx,hy,hlt⟩ := h
  have a := link_lift hx (z/9)
  have b := link_lift hy (z/9)
  rw [Nat.mod_add_div] at a b
  exact ⟨_,_,a,b,by omega⟩

def reaches (z r x : ℕ) : Prop :=
  0 < x ∧ x % 3 ≠ 0 ∧ T₁^[8*r] x = z ∧ oddCount x (8*r) = r

theorem compose {z x y r : ℕ} (a : link z x) (b : reaches x r y) :
    reaches z (r+1) y := by
  obtain ⟨_, _, ha, ka⟩ := a
  obtain ⟨hp, hu, hb, kb⟩ := b
  refine ⟨hp, hu, ?_, ?_⟩
  · rw [Nat.mul_succ, iterate_add', hb, ha]
  · rw [Nat.mul_succ, oddCount_add, hb, kb, ka]

/-- All members have exactly the same duration and odd count. -/
theorem family (r : ℕ) {z : ℕ} (hz : z % 3 ≠ 0) :
    ∃ s : Finset ℕ, s.card = 2^r ∧ ∀ y ∈ s, reaches z r y := by
  induction r generalizing z with
  | zero =>
    refine ⟨{z}, by simp, ?_⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨by omega,hz,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨u,v,hu,hv,huv⟩ := two_branches hz
    obtain ⟨s,hs,es⟩ := ih hu.2.1
    obtain ⟨t,ht,et⟩ := ih hv.2.1
    have hst : Disjoint s t := by
      refine disjoint_left.mpr ?_
      intro y hy hz'
      exact huv.ne ((es y hy).2.2.1.symm.trans (et y hz').2.2.1)
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [card_union_of_disjoint hst, hs, ht, pow_succ, mul_two]
    · intro y hy
      rcases mem_union.mp hy with h | h
      · exact compose hu (es y h)
      · exact compose hv (et y h)

theorem under_cutoff {z r U : ℕ} (hz : z % 3 ≠ 0)
    (cap : 2^(8*r)*z ≤ 3^r * U) :
    ∃ s : Finset ℕ, s.card = 2^r ∧ ∀ y ∈ s, reaches z r y ∧ y ≤ U := by
  obtain ⟨s,hs,es⟩ := family r hz
  refine ⟨s,hs,fun y hy => ⟨es y hy, ?_⟩⟩
  have H := two_pow_mul_iterate y (8*r)
  rw [(es y hy).2.2.1,(es y hy).2.2.2] at H
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^r by positivity)
  omega

/-- If a whole translated multiple can be removed from the endpoint
with a strictly positive remainder, it can be removed from the start. -/
theorem positive_pullback (x n q : ℕ)
    (h : 3^(oddCount x n) * q < T₁^[n] x) : 2^n * q < x := by
  induction n generalizing q with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    apply ih
    rw [Function.iterate_succ_apply', oddCount_succ, pow_add] at h
    rw [mul_left_comm (3^(oddCount x n)) 2 q]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with he|he
    · rw [T₁_even he, he, pow_zero, mul_one] at h
      omega
    · rw [T₁_odd he, he, pow_one, mul_comm _ 3, mul_assoc] at h
      omega

theorem old_rank {x z a b u n : ℕ} (hz : 0 < z)
    (endpt : T₁^[n] x = z + 3^a * u) (cnt : oddCount x n = b) (ba : b ≤ a) :
    ∃ y : ℕ, 0 < y ∧ T₁^[n] y = z ∧ oddCount y n = b ∧
      x = y + 2^n * (3^(a-b)*u) := by
  let q := 3^(a-b)*u
  have e : 3^a * u = 3^b * q := by
    unfold q
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ba]
  rw [e] at endpt
  have pos : 2^n*q < x := positive_pullback x n q (by rw [cnt, endpt]; omega)
  let y := x - 2^n*q
  have he : x = y + 2^n*q := (Nat.sub_add_cancel (le_of_lt pos)).symm
  have hy : oddCount y n = b := by
    rw [he] at cnt
    refine Eq.trans (oddCount_eq_of_modEq ?_) cnt
    simp [Nat.ModEq]
  rw [he, iterate_add_two_pow_mul, hy] at endpt
  exact ⟨y,Nat.sub_pos_of_lt pos,Nat.add_right_cancel endpt,hy,he⟩

theorem numerator_lt (x n : ℕ) :
    numer x n < 3^(oddCount x n)*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [numer_succ, oddCount_succ, pow_add, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with h|h
    · rw [h]; simp only [pow_zero, mul_one, one_mul, zero_mul, add_zero]
      nlinarith
    · rw [h]; simp only [pow_one, one_mul]
      have aux := Nat.mul_le_mul_right (2^n)
        (show 1 ≤ 3^(oddCount x n) from by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      nlinarith

/-- An exact relation between the endpoint and odd count on the cycle of one. -/
theorem cycle_count (k : ℕ) :
    (T₁^[k] 1 = 1 ∨ T₁^[k] 1 = 2) ∧ 2*oddCount 1 k + 1 = k + T₁^[k] 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h,eq⟩ := ih
    rw [Function.iterate_succ_apply', oddCount_succ]
    rcases h with h|h <;> rw [h] at eq ⊢
    · rw [show T₁ 1 = 2 from rfl]; omega
    · rw [show T₁ 2 = 1 from rfl]; omega

theorem cycle_bounds {p m : ℕ} (hm : 1 ≤ m) (hit : HitsBy p (5*m)) :
    (T₁^[256*m] p = 1 ∨ T₁^[256*m] p = 2) ∧
      1 ≤ oddCount p (256*m) ∧ oddCount p (256*m) ≤ 131*m := by
  obtain ⟨i,hi,he⟩ := hit
  let k := 256*m-i
  have hk : i+k = 256*m := by unfold k; omega
  rw [← hk, iterate_add', oddCount_add, he]
  have c := cycle_count k
  have := oddCount_le p i
  exact ⟨c.1,by omega,by omega⟩

theorem early_family {p m u r : ℕ} (hm : 1 ≤ m) (hit : HitsBy p (5*m))
    (hu : u < 2^(r+1)) :
    ∃ s : Finset ℕ, s.card = 2^(2*m) ∧ ∀ y ∈ s,
      reaches (T₁^[256*m] (p+2^(256*m)*u)) (2*m) y ∧ y ≤ 2^(r+224*m) := by
  obtain ⟨hc,hlo,hhi⟩ := cycle_bounds hm hit
  rw [iterate_add_two_pow_mul]
  let a := oddCount p (256*m)
  let z := T₁^[256*m] p
  have hv : 3^a % 3 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : a ≠ 0))
  have h3 : 3 ≤ 3^a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a from hlo)
  have hsmall : z ≤ 2 := by unfold z; omega
  have hw : (z+3^a*u)%3 ≠ 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hv]
    unfold z
    omega
  apply under_cutoff hw
  have hb : 3^a ≤ 2^(208*m) := by
    calc
      _ ≤ 3^(131*m) := Nat.pow_le_pow_right (by decide) hhi
      _ ≤ 2^(208*m) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide +kernel) _
  have hcap : z + 3^a*u ≤ 2^(208*m) * 2^(r+1) := by
    have aux := Nat.mul_le_mul_left (3^a) (show u+1 ≤ 2^(r+1) by omega)
    rw [Nat.mul_succ] at aux
    exact le_trans (by omega : z + 3^a*u ≤ 3^a * 2^(r+1)) (Nat.mul_le_mul_right _ hb)
  calc
    _ ≤ 2^(8*(2*m)) * (2^(208*m) * 2^(r+1)) := Nat.mul_le_mul_left _ hcap
    _ = 2 * 2^(r+224*m) := by
      rw [← pow_add, ← pow_add, show 8*(2*m)+(208*m+(r+1)) = (r+224*m)+1 by omega,
        pow_succ, mul_comm]
    _ ≤ 3^(2*m)*2^(r+224*m) := by
      apply Nat.mul_le_mul_right
      have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ 2*m by omega)
      omega

end Collatz.PeriodEleven.UnitGrid
