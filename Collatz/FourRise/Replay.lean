import Collatz.FourRise.Arithmetic
import Collatz.FourRise.Compute

namespace Collatz.FourRise

local instance twoPrimeReplay : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem splitChecked_sound {x : ℕ} {go : ℕ → ℕ → Bool}
    (ok : splitChecked x go = true) :
    go (padicValNat 2 x) (x / 2 ^ padicValNat 2 x) = true := by
  simp only [splitChecked, valB_eq, Bool.and_eq_true] at ok
  let i := Nat.land (Nat.shiftRight hints (Nat.mul 11
    (Nat.mod (Nat.sub x (Nat.land x (Nat.sub x 1))) 1861))) 2047
  let w := x >>> i
  have ho : w%2 = 1 := by
    rw [← Nat.and_one_is_mod]
    exact Nat.eq_of_beq_eq_true ok.1.1
  have eq : 2^i*w = x := by
    rw [Nat.mul_comm, ← Nat.shiftLeft_eq]
    exact Nat.eq_of_beq_eq_true ok.1.2
  have hx : x ≠ 0 := by
    intro hz
    have hw : w ≠ 0 := fun e => by simp [e] at ho
    exact (Nat.mul_ne_zero (Nat.pow_pos (show 0 < (2:ℕ) by decide)).ne' hw) (eq.trans hz)
  have he : padicValNat 2 x = i := by
    apply Nat.le_antisymm
    · by_contra! h
      have hd : 2^(i+1) ∣ x := (padicValNat_dvd_iff_le hx).mpr h
      rw [← eq, pow_succ] at hd
      have hdiv := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hd
      have := Nat.mod_eq_zero_of_dvd hdiv
      omega
    · apply (padicValNat_dvd_iff_le hx).mp
      exact ⟨w,eq.symm⟩
  rw [he, ← Nat.shiftRight_eq_div_pow]
  exact ok.2

theorem replay_sound {r b x : ℕ} (ok : replay r b x = true) :
    steps (r+1) x ≤ b := by
  induction r generalizing b x with
  | zero =>
    simp only [steps, Nat.add_zero, rise]
    by_contra! h
    have hd : 2^(b+1) ∣ x+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero x)).mpr h
    have hz : Nat.mod (Nat.add x 1) (Nat.shiftLeft 1 (Nat.add b 1)) = 0 := by
      change (x+1) % (1 <<< (b+1)) = 0
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_zero_of_dvd hd]
    rw [replay, hz] at ok
    contradiction
  | succ r ih =>
    rw [replay] at ok
    have h := splitChecked_sound ok
    simp only [Bool.and_eq_true] at h
    have ha : rise x ≤ b := Nat.le_of_ble_eq_true h.1
    have ht : replay r (b - rise x) (next x) = true := splitChecked_sound h.2
    rw [steps]
    have hi := ih ht
    omega

end Collatz.FourRise
