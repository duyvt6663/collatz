import Collatz.FourRise.SliceIndex

/-!
# Two reductions in the four-rise search

The fourth rise needs room in its input. A violation at the cutoffs
considered here requires at least fourteen odd steps before it.
In a cutoff case at the second fall, two known rises can be removed
from a direct replay by factoring the actual second peak.
-/
namespace Collatz.FourRise.Slice

variable {P k N B : ℕ} {u : ℕ → ℕ} {x y z v w a l c d p e q h : ℕ}

private theorem scale (b : Block x y a l) : 2^a * (y+1) ≤ 3^a * (x+1) := by
  rw [b.link, Nat.add_comm 1]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) 1)

private theorem chain {m : ℕ} (b : Block y z c d)
    (h : 2^m * (y+1) ≤ 3^m * (x+1)) : 2^(m+c) * (z+1) ≤ 3^(m+c) * (x+1) := by
  rw [pow_add, pow_add, Nat.mul_assoc]
  calc
    _ ≤ 2^m * (3^c * (y+1)) := Nat.mul_le_mul_left _ (scale b)
    _ = 3^c * (2^m * (y+1)) := by ring
    _ ≤ 3^c * (3^m * (x+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem needFourteen (hx : x < 2^N) (room : 3^13 * 2^N < 2^(B+1))
    (b₁ : Block x y a l) (b₂ : Block y z c d) (b₃ : Block z v p e) (b₄ : Block v w q h)
    (many : B < a+c+p+q) : 14 ≤ a+c+p := by
  by_contra! bad
  apply (Nat.not_le_of_gt room)
  calc
    _ ≤ 2^(a+c+p+q) := Nat.pow_le_pow_right (by decide) many
    _ = 2^(a+c+p) * 2^q := pow_add _ _ _
    _ ≤ 2^(a+c+p) * (v+1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) b₄.div)
    _ ≤ 3^(a+c+p) * (x+1) := chain b₃ (chain b₂ (scale b₁))
    _ ≤ 3^13 * 2^N := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hx

private theorem allow {C : ℕ} (tab : Inverses P k u) (hk : k ≤ P)
    (hc : Key k u C) (hC : 2^14 ∣ C) : Allowed k u C := by
  rcases hc with rfl|⟨b,i,_,hb,hi,hi',rfl⟩
  · exact Or.inl rfl
  refine Or.inr ⟨b,i,?_,hb,hi,hi',rfl⟩
  by_contra! bad
  have hd : 2^(b+1) ∣ u b * (2^i-1) :=
    ((Nat.mod_modEq _ _).dvd_iff (Nat.pow_dvd_pow 2 hb)).mp
      (dvd_trans (Nat.pow_dvd_pow 2 bad) hC)
  have odd : Odd (2^i-1 : ℕ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hp : 0 < 2^j := Nat.pow_pos (by decide)
    exact ⟨2^j-1, by rw [pow_succ]; omega⟩
  have hu := ((Nat.coprime_two_left.mpr odd).pow_left (b+1)).dvd_of_dvd_mul_right hd
  have hbad := ((tab.inv b hb).dvd_iff
    (Nat.pow_dvd_pow 2 (show b+1 ≤ P by omega))).mp (dvd_mul_of_dvd_right hu _)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp hbad |>
    Nat.not_succ_le_self _

theorem join (tab : Inverses P k u) (hk : k + N ≤ P) (hk' : 14 ≤ k)
    (b₁ : Block x y a l) (b₂ : Block y z c d) (b₃ : Block z v p e) (b₄ : Block v w q h)
    (hs : a+c < k) (hf : l+d < N) (many : k ≤ a+c+p+q+1) (hb : 14 ≤ a+c+p) :
    ∃ C, Allowed k u C ∧
      x + 2^(l+d)*C ≡ Collatz.FourRise.left P (u a) (u (a+c)) l (l+d) [MOD 2^(l+d)*2^k] := by
  have ha := b₁.up
  have hc := b₂.up
  obtain ⟨C, hC, ht⟩ := tab.tail (by omega) (s := a+c) (by omega) hs b₃ b₄ many
  have hd : 2^14 ∣ u (a+c) * (z+1) := by
    apply dvd_trans (Nat.pow_dvd_pow 2 hb)
    rw [pow_add]
    exact Nat.mul_dvd_mul (tab.div (by omega) hs) b₃.div
  have hd' := (Nat.dvd_add_iff_right hd).mpr
    (dvd_trans (Nat.pow_dvd_pow 2 hk') (Nat.modEq_zero_iff_dvd.mp ht))
  refine ⟨C, allow tab (by omega) hC hd', ?_⟩
  have hm : 2^(l+d)*2^k ∣ 2^P := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hh := ((tab.left b₁ b₂ hs).of_dvd hm).add_right (2^(l+d)*C)
  rw [Nat.add_assoc, ← Nat.mul_add] at hh
  simpa only [Nat.mul_zero, Nat.add_zero] using
    hh.trans ((ht.mul_left' (2^(l+d))).add_left _)

end Collatz.FourRise.Slice
