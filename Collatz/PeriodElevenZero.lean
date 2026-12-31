import Collatz.Affine

/-!
# Permanent inputs at a common contraction threshold

A date determines the rank when the inverse multiplier lies in [K,2K).
The bound on the affine correction controls the size of each fiber.
Different dates can still give the same endpoint, so we pay for the dates.
-/

namespace Collatz.PeriodEleven.Zero

open Finset Collatz.Cycles Collatz.Affine

def permanent (x : ℕ) : Prop := 0 < x ∧ ∀ t : ℕ, T₁^[t] x ≠ 1

theorem forward {x : ℕ} (hx : permanent x) (t : ℕ) : permanent (T₁^[t] x) := by
  refine ⟨iterate_T₁_pos hx.1 t, ?_⟩
  intro j
  rw [← Function.iterate_add_apply]
  exact hx.2 _

def window (K t k : ℕ) : Prop := K * 3^k ≤ 2^t ∧ 2^t < 2 * (K * 3^k)

theorem rank_eq {K t i j : ℕ} (a : window K t i) (b : window K t j) : i = j := by
  have one (u v : ℕ) (hu : window K t u) (hv : window K t v) : v ≤ u := by
    by_contra! h
    have he := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show u+1 ≤ v from h))
    rw [pow_succ, ← mul_assoc] at he
    unfold window at hu hv
    omega
  exact le_antisymm (one j i b a) (one i j a b)

theorem cutoff {x t K W X : ℕ} (hx : x ≤ X) (h : window K t (oddCount x t))
    (he : numer x t ≤ 3^(oddCount x t)*W) :
    K * T₁^[t] x ≤ X+W := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^(oddCount x t))
  calc
    _ = (K * 3^(oddCount x t)) * T₁^[t] x := by ring
    _ ≤ 2^t * T₁^[t] x := Nat.mul_le_mul_right _ h.1
    _ ≤ _ := by
      rw [two_pow_mul_iterate, mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) he

theorem span {x y t K W : ℕ}
    (hx : window K t (oddCount x t)) (hy : window K t (oddCount y t))
    (he : numer y t ≤ 3^(oddCount y t)*W)
    (hz : T₁^[t] x = T₁^[t] y) : x ≤ y+W := by
  have h := two_pow_mul_iterate x t
  rw [hz, two_pow_mul_iterate, rank_eq hx hy] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^(oddCount y t))
  rw [mul_add]
  omega

/-- No additional factor for the rank at a given date. -/
theorem pack (S D : Finset ℕ) (t : ℕ → ℕ) (K W : ℕ)
    (ht : ∀ x ∈ S, t x ∈ D)
    (hw : ∀ x ∈ S, window K (t x) (oddCount x (t x)))
    (he : ∀ x ∈ S, numer x (t x) ≤ 3^(oddCount x (t x))*W) :
    #S ≤ (W+1) * (#D * #(S.image fun x => T₁^[t x] x)) := by
  let f := fun x => (t x, T₁^[t x] x)
  have hf : ∀ z ∈ S.image f, #{x ∈ S | f x = z} ≤ W+1 := by
    intro z hz
    let A := S.filter fun x => f x = z
    have ha : A.Nonempty := by
      obtain ⟨x,hx,hxz⟩ := mem_image.mp hz
      exact ⟨x,mem_filter.mpr ⟨hx,hxz⟩⟩
    let y := A.min' ha
    obtain ⟨hy, hyz⟩ := mem_filter.mp (show y ∈ A from min'_mem A ha)
    have hsub : A ⊆ Icc y (y+W) := by
      intro x hx
      obtain ⟨hxS,hxz⟩ := mem_filter.mp hx
      have eq : f x = f y := hxz.trans hyz.symm
      obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      have hwx := hw x hxS
      rw [h1] at hwx h2
      exact mem_Icc.mpr ⟨min'_le A x hx, span hwx (hw y hy) (he y hy) h2⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have sub : S.image f ⊆ D ×ˢ (S.image fun x => T₁^[t x] x) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨ht x hx, mem_image.mpr ⟨x,hx,rfl⟩⟩
  have bound := card_le_card sub
  rw [card_product] at bound
  exact (card_le_mul_card_image S (W+1) hf).trans (Nat.mul_le_mul_left _ bound)


/-- Clear the same denominator for stops at all dates through B. -/
theorem scaled_band {x t B W : ℕ} (ht : t ≤ B)
    (he : numer x t ≤ 3^(oddCount x t)*W) :
    ∃ d : ℕ, 3^B*x ≤ d*T₁^[t] x ∧ d*T₁^[t] x ≤ 3^B*(x+W) := by
  let j := oddCount x t
  have hj : j ≤ B := (oddCount_le x t).trans ht
  have h : 3^B = 3^(B-j)*3^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  refine ⟨3^(B-j)*2^t, ?_, ?_⟩
  · rw [mul_assoc, two_pow_mul_iterate, h, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [mul_assoc, two_pow_mul_iterate, h, mul_assoc, mul_add (3^j)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)

/-- Distinct dates do not cost extra at a sufficiently large endpoint.
Only x ≤ y+M is needed for this direction of the fiber bound. -/
theorem high_span {x y t s B M W : ℕ}
    (ht : t ≤ B) (hs : s ≤ B)
    (hx : numer x t ≤ 3^(oddCount x t)*W)
    (hy : numer y s ≤ 3^(oddCount y s)*W)
    (hm : x ≤ y+M)
    (hz : T₁^[t] x = T₁^[s] y)
    (high : 3^B*(M+W) < T₁^[s] y) : x ≤ y+W := by
  obtain ⟨d, dl, du⟩ := scaled_band ht hx
  obtain ⟨e, el, eu⟩ := scaled_band hs hy
  rw [hz] at dl du
  have hde : d ≤ e := by
    by_contra! h
    have low := Nat.mul_le_mul_right (T₁^[s] y) (show e+1 ≤ d from h)
    rw [add_mul, one_mul] at low
    have up := du.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm W))
    rw [Nat.add_assoc, Nat.mul_add] at up
    omega
  exact Nat.le_of_mul_le_mul_left
    (dl.trans ((Nat.mul_le_mul_right _ hde).trans eu)) (by positivity : 0 < 3^B)


def agrees (x y : ℕ) : Prop :=
  ∃ t : ℕ, T₁^[t] x = T₁^[t] y ∧ oddCount x t = oddCount y t

noncomputable def score (U : ℕ) : ℕ := by
  classical
  exact #{z ∈ (Icc 1 U) ×ˢ (Icc 1 U) |
    permanent z.1 ∧ permanent z.2 ∧ agrees z.1 z.2}

theorem cubic_gain (S D : Finset ℕ) (t : ℕ → ℕ) (K W X U p : ℕ)
    (hp : ∀ x ∈ S, permanent x) (hx : ∀ x ∈ S, x ≤ X)
    (ht : ∀ x ∈ S, t x ∈ D)
    (hw : ∀ x ∈ S, window K (t x) (oddCount x (t x)))
    (he : ∀ x ∈ S, numer x (t x) ≤ 3^(oddCount x (t x))*W)
    (hk : 0 < K) (hu : X+W ≤ K*U)
    (hgain : (W+1)*#D*U^3 < p^3 * #S) : U^3 < p^3 * score U := by
  classical
  let E := S.image fun x => T₁^[t x] x
  have hd : #E ≤ score U := by
    unfold score
    let g := fun z : ℕ => (z,z)
    have hg : Function.Injective g := fun a b h => congrArg Prod.fst h
    rw [← card_image_of_injective E hg]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hxS,rfl⟩ := mem_image.mp hy
    have h := forward (hp x hxS) (t x)
    have hi : T₁^[t x] x ∈ Icc 1 U := mem_Icc.mpr ⟨h.1,
      Nat.le_of_mul_le_mul_left ((cutoff (hx x hxS) (hw x hxS) (he x hxS)).trans hu) hk⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,h,h,⟨0,rfl,rfl⟩⟩
  by_contra! bad
  apply Nat.not_le_of_gt hgain
  calc
    _ ≤ p^3 * ((W+1) * (#D * #E)) := Nat.mul_le_mul_left _ (pack S D t K W ht hw he)
    _ = (W+1)*#D*(p^3 * #E) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (p^3) hd).trans bad)

end Collatz.PeriodEleven.Zero
