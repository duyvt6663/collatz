import Collatz.FourRise.SliceBounds

namespace Collatz.FourRise.Slice

variable {B x y z a l c d : ℕ}

private theorem exactPeak (b₁ : Block x y a l) (b₂ : Block y z c d) :
    3^(a+c)*(x+1) + (3^c*(2^l-1))*2^a - 2^(a+c+l) = 2^(a+c+l+d)*z := by
  have hp : 0 < 2^l := Nat.pow_pos (by decide)
  have he : 1 + (2^l-1) = 2^l := by omega
  have h : 3^(a+c)*(x+1) + (3^c*(2^l-1))*2^a = 2^(a+c+l+d)*z + 2^(a+c+l) := by
    calc
      _ = 3^c*(3^a*(x+1)) + (3^c*(2^l-1))*2^a := by rw [pow_add]; ring
      _ = 2^a * 3^c * (1 + (2^l-1) + 2^l*y) := by rw [b₁.link]; ring
      _ = 2^a*2^l * (3^c*(y+1)) := by rw [he]; ring
      _ = _ := by rw [b₂.link, pow_add, pow_add, pow_add]; ring
  rw [h, Nat.add_sub_cancel]

private theorem oddPart {i : ℕ} (ho : z % 2 = 1) :
    (2^i*z) / 2 ^ padicValNat 2 (2^i*z) = z := by
  have hpos : 0 < 2^i := Nat.pow_pos (by decide)
  have hx : 2^i*z ≠ 0 := Nat.mul_ne_zero hpos.ne' (by omega)
  have he : padicValNat 2 (2^i*z) = i := by
    apply Nat.le_antisymm
    · by_contra! h
      have hd : 2^(i+1) ∣ 2^i*z := (padicValNat_dvd_iff_le hx).mpr h
      rw [pow_succ] at hd
      have hdiv := Nat.dvd_of_mul_dvd_mul_left hpos hd
      have := Nat.mod_eq_zero_of_dvd hdiv
      omega
    · exact (padicValNat_dvd_iff_le hx).mp (Nat.dvd_mul_right _ _)
  rw [he, Nat.mul_div_cancel_left _ hpos]

theorem edge_sound (b₁ : Block x y a l) (b₂ : Block y z c d) (ho : z % 2 = 1)
    (hs : a+c ≤ B) (ok : edge B (a+c) a l x = true) : a+c+steps 2 z ≤ B := by
  have ht := splitChecked_sound ok
  let E : ℕ := 3^(a+c)*(x+1) + ((3^(a+c-a)*((1 <<< l)-1)) <<< a) - (1 <<< (a+c+l))
  change replay 1 (B-(a+c)) (E / 2^padicValNat 2 E) = true at ht
  have he : E = 2^(a+c+l+d)*z := by
    simp only [E, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_sub_cancel_left]
    exact exactPeak b₁ b₂
  rw [he, oddPart ho] at ht
  have hh : steps 2 z ≤ B-(a+c) := replay_sound ht
  omega

end Collatz.FourRise.Slice
