import DUpgrade
import DHard
import Batteries.Tactic.OpenPrivate
namespace Descent
open Collatz Cycles
open private residue_solve climb fall from DHard

private theorem delayed_landing (a : ℕ) (ha : 16 ≤ a) :
    ∃ y, 65535 ≤ y ∧ y < 27*4^a ∧ y%27 = 22 ∧ y%4 = 3 ∧
      (∀ i < a, T₁^[i] y < T₁^[i+1] y) ∧ 2*T₁^[2*a] y ≤ y ∧ 2^a ∣ T₁^[a] y := by
  have co : Nat.Coprime (2^a) 27 := (show Nat.Coprime 2 27 by decide).pow_left a
  obtain ⟨r,hr⟩ := residue_solve co 23
  obtain ⟨s,hs⟩ := residue_solve ((show Nat.Coprime 3 2 by decide).pow a a) 1
  let u := Nat.chineseRemainder co s r
  have h₂ : 3^a*u.val ≡ 1 [MOD 2^a] := (u.property.1.mul_left _).trans hs
  have h₃ : 2^a*u.val ≡ 23 [MOD 27] := (u.property.2.mul_left _).trans hr
  have hp : 0 < u.val := by
    by_contra! h
    rw [show u.val = 0 by omega, Nat.mul_zero] at h₃
    exact (by decide : ¬ 0 ≡ 23 [MOD 27]) h₃
  let y := 2^a*u.val-1
  have hy : y+1 = 2^a*u.val := Nat.sub_add_cancel (Nat.mul_pos (by positivity) hp)
  have hu := Nat.chineseRemainder_lt_mul co s r (by positivity) (by decide)
  have hmin : 65536 ≤ 2^a :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 16 ≤ a)
  have hymin : 65536 ≤ y+1 := hy.symm ▸ hmin.trans (Nat.le_mul_of_pos_right _ hp)
  have hymax : y+1 < 27*4^a := by
    rw [hy, show 4 = 2*2 from rfl, Nat.mul_pow, Nat.mul_comm 27, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
  have hf : 4 ∣ y+1 := by
    rw [hy]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a)) _
  rw [← hy] at h₃
  unfold Nat.ModEq at h₃
  obtain ⟨peak,up⟩ := climb a u.val hp
  refine ⟨y,by omega,by omega,by omega,by omega,up,?_⟩
  have ht : T₁^[a] y + 1 = 3^a*u.val := by
    simpa only [y, Nat.sub_self, pow_zero, Nat.one_mul] using peak a le_rfl
  rw [← ht] at h₂
  have hd : 2^a ∣ T₁^[a] y := by
    simpa only [Nat.add_sub_cancel] using
      (Nat.modEq_iff_dvd' (by omega : 1 ≤ T₁^[a] y+1)).mp h₂.symm
  refine ⟨?_,hd⟩
  obtain ⟨q,hq⟩ := hd
  rw [two_mul a, Function.iterate_add_apply, hq, fall]
  have gap : 2*3^a ≤ (2:ℕ)^a*2^a := by
    rw [← pow_add, show a+a = 2*a by omega, pow_mul]
    clear * - ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ, pow_succ (2^2)]; omega
  have h := Nat.mul_le_mul_right u.val gap
  rw [Nat.mul_assoc, Nat.mul_assoc, ← ht, ← hy, hq, Nat.mul_add, Nat.mul_one] at h
  have hlt : 2^a*(2*q) < 2^a*(y+1) := by
    rw [Nat.mul_left_comm]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)

/-- The first drop is at date two, but the improvement can be delayed
    arbitrarily long, even for an eligible first landing. -/
theorem delayed_upgrade (a : ℕ) (ha : 16 ≤ a) :
    ∃ p z y, Eligible p ∧ UpgradeStart z ∧ Eligible y ∧ p < y ∧ y < z ∧
      z < 36*4^a ∧ 3*p+1 = 2*z ∧ T₁ p = z ∧ z < T₁ z ∧ T₁ z = 2*y ∧
      T₁^[2] z = y ∧ (∀ k ≤ a+2, p < T₁^[k] z) ∧ T₁^[2*a+2] z < p ∧ 2^a ∣ T₁^[a] y ∧
      (∀ i < a, T₁^[i] y < T₁^[i+1] y) ∧ z%36 = 29 := by
  obtain ⟨y,hb,hu,h27,h4,rise,hd,hdv⟩ := delayed_landing a ha
  let p := (8*y-5)/9
  let z := (4*y-1)/3
  have link : 3*p+1 = 2*z := by unfold z p; omega
  have h1 : T₁ z = 2*y := by rw [T₁_odd (by unfold z; omega : z%2 = 1)]; unfold z; omega
  have h2 : T₁^[2] z = y := by
    change T₁ (T₁ z) = y
    rw [h1,T₁_even (by omega : (2*y)%2 = 0)]
    omega
  have hp : p < y := by unfold p; omega
  have hz : y < z := by unfold z; omega
  refine ⟨p,z,y,by unfold Eligible p; omega,by unfold UpgradeStart z; omega,
    by unfold Eligible; omega,hp,hz,by unfold z; omega,link,?_,by omega,h1,h2,?_,?_,hdv,rise,by unfold z; omega⟩
  · rw [T₁_odd (by unfold p; omega : p%2 = 1)]
    omega
  · intro k hk
    match k with
    | 0 => exact hp.trans hz
    | 1 => change p < T₁ z; omega
    | k+2 =>
      rw [Function.iterate_add_apply, h2]
      have hle (n : ℕ) (h : n ≤ a) : y ≤ T₁^[n] y := by
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (ih (by omega)).trans (rise _ (by omega)).le
      exact hp.trans_le (hle _ (by omega))
  · rw [Function.iterate_add_apply, h2]
    unfold p
    omega

end Descent
