import Collatz.FourRise.Arithmetic

/-!
# Exhaustive alternatives at the input cutoff

When the first N parity bits finish during either of the first two
blocks they fix the input. Otherwise the third and fourth rises impose
one of a finite family of residues on the preceding blocks.
-/
namespace Collatz.FourRise

variable {P k N : ℕ} {u : ℕ → ℕ} {x y z v w a l c d p e q h : ℕ}

private theorem fixInput (hn : x < 2^N) {t : ℕ} (ht : x ≡ t [MOD 2^N]) :
    x = t % 2^N := (Nat.mod_eq_of_lt hn).symm.trans ht

private theorem vanish {j m b t : ℕ} (hh : N ≤ j+m)
    (hb : 2^j ∣ b) (ht : 2^m ∣ t) : b*t ≡ 0 [MOD 2^N] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  apply dvd_trans (Nat.pow_dvd_pow 2 hh)
  rw [pow_add]
  exact Nat.mul_dvd_mul hb ht

theorem Inverses.endOne (tab : Inverses P k u) (hk : k ≤ P)
    (hn : N ≤ k) (hx : x < 2^N) (b : Block x y a l) (ha : a < k) (h : N ≤ a+l) :
    x = one P (u a) % 2^N := by
  have hv : u a * (2^l*y) ≡ 0 [MOD 2^N] :=
    vanish h (tab.div hk ha) (Nat.dvd_mul_right _ _)
  have hc := (tab.first b ha).of_dvd (Nat.pow_dvd_pow 2 (hn.trans hk))
  rw [Nat.mul_add, Nat.mul_one] at hc
  have h1 := hc.trans (hv.add_left (u a))
  rw [Nat.add_zero] at h1
  have h2 : one P (u a) + 1 ≡ u a [MOD 2^N] := by
    have hp : 0 < 2^P := Nat.pow_pos (by decide)
    rw [one, Nat.add_assoc, Nat.sub_add_cancel hp]
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (hn.trans hk))).add_left (u a)
  exact fixInput hx ((Nat.ModEq.refl 1).add_right_cancel (h1.trans h2.symm))

theorem Inverses.endLow (tab : Inverses P k u) (hk : k ≤ P)
    (hn : N ≤ k) (hx : x < 2^N) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (ha : a < k) (h : N ≤ a+l+c) :
    x = low P (u a) l % 2^N := by
  have hv : 2^l * (u a * (y+1)) ≡ 0 [MOD 2^N] := by
    apply vanish (j := l) (m := a+c) (by omega) (dvd_refl _)
    rw [pow_add]
    exact Nat.mul_dvd_mul (tab.div hk ha) b₂.div
  have ht := ((tab.firstLow b₁ ha).of_dvd
    (Nat.pow_dvd_pow 2 (hn.trans hk))).trans (hv.add_left _)
  rw [Nat.add_zero] at ht
  exact fixInput hx ht

theorem Inverses.endBase (tab : Inverses P k u) (hk : k ≤ P)
    (hn : N ≤ k) (hx : x < 2^N) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (hs : a+c < k) (h : N ≤ a+c+(l+d)) :
    x = base P (u a) (u (a+c)) l % 2^N := by
  have hv : 2^(l+d) * (u (a+c) * z) ≡ 0 [MOD 2^N] :=
    vanish (j := l+d) (m := a+c) (by omega) (dvd_refl _)
      (dvd_mul_of_dvd_left (tab.div hk hs) z)
  have ht := ((tab.second b₁ b₂ hs).of_dvd
    (Nat.pow_dvd_pow 2 (hn.trans hk))).trans (hv.add_left _)
  rw [Nat.add_zero] at ht
  exact fixInput hx ht

def tailKey (k U e : ℕ) := (U * (2^e-1)) % 2^k

/-- Include zero when the first three rises already supply k odd steps. -/
def Key (k : ℕ) (u : ℕ → ℕ) (C : ℕ) : Prop :=
  C = 0 ∨ ∃ b e, 3 ≤ b ∧ b < k ∧ 0 < e ∧ e ≤ k-b ∧ C = tailKey k (u b) e

theorem Key.bound {C : ℕ} (hc : Key k u C) : C < 2^k := by
  rcases hc with rfl | ⟨_, _, _, _, _, _, rfl⟩
  · exact Nat.pow_pos (by decide)
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem clip {b U : ℕ} (hb : b < k) (hu : 2^b ∣ U) :
    tailKey k U (min e (k-b)) ≡ U*(2^e-1) [MOD 2^k] := by
  unfold tailKey
  refine (Nat.mod_modEq _ _).trans ?_
  rcases le_total e (k-b) with he | he
  · rw [min_eq_left he]
  rw [min_eq_right he]
  have hv {i : ℕ} (hi : k-b ≤ i) : U*(2^i-1) + U ≡ 0 [MOD 2^k] := by
    have hpos : 0 < 2^i := Nat.pow_pos (by decide)
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2^i from hpos)]
    exact vanish (m := i) (by omega) hu (dvd_refl _)
  exact (Nat.ModEq.refl U).add_right_cancel ((hv le_rfl).trans (hv he).symm)

theorem Inverses.tail (tab : Inverses P k u) (hk : k ≤ P)
    {s : ℕ} (hs0 : 2 ≤ s) (hs : s < k) (b₃ : Block z v p e) (b₄ : Block v w q h)
    (many : k ≤ s+p+q+1) :
    ∃ C, Key k u C ∧ u s * (z+1) + C ≡ 0 [MOD 2^k] := by
  by_cases hb : k ≤ s+p
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [Nat.add_zero]
    exact vanish hb (tab.div hk hs) b₃.div
  have hb' := Nat.lt_of_not_ge hb
  have hp := b₃.up
  have he := b₃.down
  refine ⟨_, Or.inr ⟨s+p, min e (k-(s+p)), by omega, hb', by omega, by omega, rfl⟩, ?_⟩
  have ht := ((tab.advance b₃ hb').of_dvd (Nat.pow_dvd_pow 2 hk)).add
    (clip (e := e) hb' (tab.div hk hb'))
  have hpos : 0 < 2^e := Nat.pow_pos (by decide)
  rw [← Nat.mul_add, show 1+2^e*v+(2^e-1) = 2^e*(v+1) by rw [Nat.mul_add, Nat.mul_one]; omega] at ht
  apply ht.trans
  apply vanish (j := s+p) (m := e+q) (by omega) (tab.div hk hb')
  rw [pow_add]
  exact Nat.mul_dvd_mul (dvd_refl _) b₄.div

theorem Inverses.join (tab : Inverses P k u) (hk : k + N ≤ P)
    (b₁ : Block x y a l) (b₂ : Block y z c d) (b₃ : Block z v p e) (b₄ : Block v w q h)
    (hs : a+c < k) (hf : l+d < N) (many : k ≤ a+c+p+q+1) :
    ∃ C, Key k u C ∧
      x + 2^(l+d)*C ≡ Collatz.FourRise.left P (u a) (u (a+c)) l (l+d) [MOD 2^(l+d)*2^k] := by
  have ha := b₁.up
  have hc := b₂.up
  obtain ⟨C, hC, ht⟩ := tab.tail (by omega) (s := a+c) (by omega) hs b₃ b₄ many
  refine ⟨C, hC, ?_⟩
  have hm : 2^(l+d)*2^k ∣ 2^P := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hh := ((tab.left b₁ b₂ hs).of_dvd hm).add_right (2^(l+d)*C)
  rw [Nat.add_assoc, ← Nat.mul_add] at hh
  simpa only [Nat.mul_zero, Nat.add_zero] using
    hh.trans ((ht.mul_left' (2^(l+d))).add_left _)

end Collatz.FourRise
