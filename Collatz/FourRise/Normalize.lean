import Collatz.FourRise.Verify

/-!
# Group the first rise by the size of the first two falls

For a window of width W, moving t < W steps into the first rise replaces
x + 1 by 3^t (x + 1) / 2^t. The next odd valley is unchanged.
After one such reduction, only first rises of the form 1 + W i need
to be considered. Reverse replay restores every eligible original.
-/
namespace Collatz.FourRise.Dyadic

variable {x y z a l t W n N B : ℕ}

/-- Pick the power of two W such that 2W ≤ n < 4W. -/
theorem cover (hn : 2 ≤ n) : ∃ j : ℕ, 2*2^j ≤ n ∧ n < 4*2^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · exact ⟨0, by simpa using hn, by simpa using h⟩
    obtain ⟨j,hl,hu⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨j+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- A point t odd steps into the first rise. -/
def Moved (x z t : ℕ) : Prop := 3^t*(x+1) = 2^t*(z+1)

theorem move (b : Block x y a l) (ht : t < a) :
    ∃ z, Moved x z t ∧ Block z y (a-t) l := by
  obtain ⟨u,hu⟩ := b.div
  have he : 2^a = 2^t * 2^(a-t) := by rw [← pow_add, Nat.add_sub_of_le ht.le]
  let v := 3^t * 2^(a-t) * u
  have hv : 0 < v := by
    have hu' : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hu
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hu'
  refine ⟨v-1, ?_, ⟨by omega, b.down, ?_, ?_⟩⟩
  · rw [Moved, Nat.sub_add_cancel hv, hu, he]
    unfold v
    ring
  · rw [Nat.sub_add_cancel hv]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := t) (by decide))
    calc
      _ = 3^a * (x+1) := by
        have he3 : 3^a = 3^t * 3^(a-t) := by rw [← pow_add, Nat.add_sub_of_le ht.le]
        rw [he3, hu, he]
        unfold v
        ring
      _ = _ := by rw [b.link, he, Nat.mul_assoc]
  · rw [Nat.sub_add_cancel hv]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem moved_lt (h : Moved x z t) (hx : x < 2^N) (ht : t < W) :
    z < 2^(N+(W-1)) := by
  have hp : 0 < 2^t := Nat.pow_pos (by decide)
  have he : 3^t ≤ 2^t * 2^t := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  change z+1 ≤ 2^(N+(W-1))
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    2^t*(z+1) = 3^t*(x+1) := Eq.symm h
    _ ≤ 2^t*2^t*2^N := Nat.mul_le_mul he hx
    _ ≤ 2^t*2^(N+(W-1)) := by
      rw [Nat.mul_assoc, ← pow_add (2:ℕ) t N]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- The inverse of one odd shortcut step, applied only when 3 divides z+1. -/
def back (z : ℕ) := 2*((z+1)/3)-1

private theorem retreat (h : Moved x z (t+1)) :
    3 ∣ z+1 ∧ Moved x (back z) t := by
  have h3 : 3 ∣ z+1 := by
    apply ((show Nat.Coprime 3 2 by decide).pow_right (t+1)).dvd_of_dvd_mul_left
    rw [← show 3^(t+1)*(x+1) = 2^(t+1)*(z+1) from h, pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hv := Nat.mul_div_cancel' h3
  have hb : back z + 1 = 2*((z+1)/3) := by unfold back; omega
  refine ⟨h3, ?_⟩
  unfold Moved at h ⊢
  rw [pow_succ, pow_succ] at h
  rw [hb]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3:ℕ))
  calc
    _ = 3^t * 3 * (x+1) := by ring
    _ = 2^t * 2 * (z+1) := h
    _ = 3*(2^t*(2*((z+1)/3))) := by
      conv_lhs => rw [← hv]
      ring

def validStart (N B z : ℕ) := Nat.ble (2^N) z || replay 3 B z

def restore (N B : ℕ) : ℕ → ℕ → Bool
  | 0, z => validStart N B z
  | T+1, z => validStart N B z &&
      (!Nat.beq ((z+1)%3) 0 || restore N B T (back z))

private theorem validStart_sound (hx : x < 2^N) (ok : validStart N B x = true) :
    steps 4 x ≤ B := by
  rcases (Bool.or_eq_true _ _).mp ok with h | h
  · exact False.elim (hx.not_ge (Nat.le_of_ble_eq_true h))
  · exact replay_sound h

theorem restore_sound {T : ℕ} (hx : x < 2^N) (h : Moved x z t) (ht : t ≤ T)
    (ok : restore N B T z = true) : steps 4 x ≤ B := by
  induction T generalizing z t with
  | zero =>
    obtain rfl : t = 0 := by omega
    have he : x = z := by simpa [Moved] using h
    subst z
    exact validStart_sound hx ok
  | succ T ih =>
    rw [restore, Bool.and_eq_true] at ok
    cases t with
    | zero =>
      have he : x = z := by simpa [Moved] using h
      subst z
      exact validStart_sound hx ok.1
    | succ t =>
      obtain ⟨hd, hm⟩ := retreat h
      have hc := ok.2
      rw [Nat.mod_eq_zero_of_dvd hd] at hc
      exact ih hm (by omega) hc

end Collatz.FourRise.Dyadic
