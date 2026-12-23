import Collatz.FourRise.SliceIndex

/-!
# Coverage of the grouped residue filter

After division by the fall factor, the quotient of Z agrees with
C + S + floor(x/2^f). Truncating the three summands produces at
most two carries. The same proof applies to every overlapping window.
-/
namespace Collatz.FourRise.Slice

variable {t : Data} {N k P g f start D C S x Z : ℕ} {zs : List ℕ}

private theorem quotient (hp : k ≤ P) (hs : S ≤ 2^P)
    (hj : x + 2^f*C ≡ Z+2^f*(2^P-S) [MOD 2^f*2^k]) :
    Z / 2^f ≡ C + S + x / 2^f [MOD 2^k] := by
  have hh := hj.add_right (2^f*S)
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_assoc Z, ← Nat.mul_add, Nat.sub_add_cancel hs] at hh
  have hz : 2^f*2^P ≡ 0 [MOD 2^f*2^k] := Nat.modEq_zero_iff_dvd.mpr
    (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 2 hp))
  have he := hh.trans (hz.add_left Z)
  rw [Nat.add_zero] at he
  have hd := congrArg (fun n => n / 2^f) (show _ % (2^f*2^k) = _ from he.symm)
  simp only [Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (show 0 < (2:ℕ) by decide))] at hd
  rw [Nat.add_comm (C+S)]
  exact hd

private theorem truncated {r w a b y : ℕ} (hl : y < 2^r) (hr : r+w ≤ k)
    (hj : a ≡ b+S+y [MOD 2^k]) :
    ∃ u ≤ 2, (a >>> r) % 2^w = ((b >>> r) + (S >>> r) + u) % 2^w := by
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have hm : 2^r*2^w ∣ 2^k := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 hr
  have h : a / 2^r % 2^w = (b+S+y) / 2^r % 2^w := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (b+S+y)]
    exact congrArg (fun n => n / 2^r) (show _ % (2^r*2^w) = _ from hj.of_dvd hm)
  have eq : ∃ u ≤ 2, (b+S+y) / 2^r = b / 2^r + S / 2^r + u := by
    rw [Nat.add_div hp, Nat.add_div hp, Nat.div_eq_of_lt hl]
    split <;> split
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
  obtain ⟨u, hu, e⟩ := eq
  refine ⟨u, hu, ?_⟩
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h, e]

theorem hit (layers : Span (Layer t P k g zs) 0 (3*D)) (hb : 14 ≤ k)
    (hp : k ≤ P) (hg : g ≤ k) (hd : 3*D ≤ g)
    (hn : N ≤ g+2) (hs : S ≤ 2^P) (hx : x < 2^N)
    (hc : Allowed k (t.get P) C)
    (hj : x + 2^f*C ≡ Z+2^f*(2^P-S) [MOD 2^f*2^k])
    (lo : 2 ≤ start) (h₁ : start ≤ f) (h₂ : f < start+3*D) :
    noBit Z g (2^(k-g)-1) (bitmap S (2^(k-g)) g zs) start = false := by
  let i := f-start
  have hi : i < 3*D := by unfold i; omega
  have id : start + g = f + (g-i) := by unfold i; omega
  have hl : x / 2^f < 2^(g-i) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨u, hu, h⟩ := truncated (w := k-g) hl (by omega) (quotient hp hs hj)
  obtain ⟨z, hz, hOK⟩ := layers i (Nat.zero_le _) hi
  obtain ⟨_, hbit⟩ := byKey_at hOK hb hc
  have hz' : z.testBit ((C >>> (g-i)) % 2^(k-g)) = true := by
    rw [← flag_eq, ← Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.eq_of_beq_eq_true hbit
  have hone := bitmap_bit (S := S) (r := g) hz hz' hu
  rw [← h, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, ← id] at hone
  change Nat.beq (flag _ ((Z >>> (start+g)) &&& (2^(k-g)-1))) 0 = false
  rw [Nat.and_two_pow_sub_one_eq_mod, hone]
  rfl

end Collatz.FourRise.Slice
