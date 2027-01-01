import Collatz.PeriodElevenZero

/-!
# Common rules for separated paired inputs

Use a cap on eligible inputs in each short interval. The same separated
set works at both stops. For unequal dates the next parity comparison
changes on exactly one of the two inputs after lifting the source.
-/

namespace Collatz.PeriodEleven.Common

open Finset Collatz.Cycles Collatz.Affine Collatz.PeriodEleven.Zero

def spaced (A : Finset ℕ) (W : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → x + W < y

/-- A greedy choice costs only the local population cap. -/
theorem thin (A : Finset ℕ) (W L : ℕ)
    (cap : ∀ x : ℕ, #(A ∩ Icc x (x+W)) ≤ L) :
    ∃ B ⊆ A, #A ≤ L * #B ∧ spaced B W := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨∅, Subset.rfl, by simp, by simp [spaced]⟩
    let x := A.min' hA
    have hx : x ∈ A := A.min'_mem hA
    let R := A.filter fun y => x+W < y
    have sub : R ⊆ A := filter_subset _ _
    have hR : ∀ y ∈ R, x+W < y := fun _ h => (mem_filter.mp h).2
    have hn : R ⊂ A := by
      refine ⟨sub, fun h => ?_⟩
      have := hR x (h hx)
      omega
    obtain ⟨B,hB,hsize,hgap⟩ := ih R hn fun u =>
      (card_le_card (inter_subset_inter_right sub)).trans (cap u)
    have hg : ∀ y ∈ B, x+W < y := fun y h => hR y (hB h)
    have nx : x ∉ B := fun h => by have := hg x h; omega
    refine ⟨insert x B, insert_subset hx (hB.trans sub), ?_, ?_⟩
    · have cov : A ⊆ (A ∩ Icc x (x+W)) ∪ R := by
        intro y hy
        by_cases c : x+W < y
        · exact mem_union_right _ (mem_filter.mpr ⟨hy,c⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_Icc.mpr
            ⟨A.min'_le _ hy, le_of_not_gt c⟩⟩)
      rw [card_insert_of_notMem nx, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add (cap x) hsize))
    · intro u hu v hv huv
      rcases mem_insert.mp hu with rfl|hu
      · rcases mem_insert.mp hv with rfl|hv
        · omega
        · exact hg _ hv
      · rcases mem_insert.mp hv with rfl|hv
        · have := hg _ hu
          omega
        · exact hgap _ hu _ hv huv

/-- The color may encode both rules at once. -/
theorem common_rule {ι : Type} [DecidableEq ι] (A : Finset ℕ) (W L : ℕ)
    (cap : ∀ x : ℕ, #(A ∩ Icc x (x+W)) ≤ L) (ha : A.Nonempty) (f : ℕ → ι) :
    ∃ c ∈ A.image f, ∃ S ⊆ A, (∀ x ∈ S, f x = c) ∧ spaced S W ∧
      #A ≤ L * (#S * #(A.image f)) := by
  obtain ⟨B,sub,hb,hs⟩ := thin A W L cap
  obtain ⟨c,hc,hm⟩ := exists_max_image (A.image f) (fun i => #(B.filter fun x => f x = i))
    (ha.image f)
  let S := B.filter fun x => f x = c
  have sb : S ⊆ B := filter_subset _ _
  refine ⟨c,hc,S,sb.trans sub,fun _ h => (mem_filter.mp h).2,
    fun x hx y hy h => hs x (sb hx) y (sb hy) h, hb.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hi : B.image f ⊆ A.image f := image_mono f sub
  exact (card_le_mul_card_image B #S (fun i h => hm i (hi h))).trans
    (Nat.mul_le_mul_left _ (card_le_card hi))

/-- Can be used for each role and date independently, including the
tripled input. The function g describes the input to that role. -/
theorem distinct_stops {S : Finset ℕ} {W : ℕ} (h : spaced S W) (g t : ℕ → ℕ)
    (near : ∀ x ∈ S, ∀ y ∈ S, x < y →
        T₁^[t x] (g x) = T₁^[t y] (g y) → y ≤ x+W) :
    Set.InjOn (fun x => T₁^[t x] (g x)) (S : Set ℕ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with l|e|l
  · exact False.elim ((h x hx y hy l).not_ge (near x hx y hy l he))
  · exact e
  · exact False.elim ((h y hy x hx l).not_ge (near y hy x hx l he.symm))


/-- Select a single entire prefix class before choosing the later rule. -/
theorem residue_rule {ι : Type} [DecidableEq ι] (A : Finset ℕ) (B W : ℕ)
    (hw : W < 2^B) (ha : A.Nonempty) (f : ℕ → ι) :
    ∃ D ⊆ A, ∃ S ⊆ D, ∃ r c,
      (∀ x ∈ D, x % (2^B) = r) ∧ spaced D W ∧
      (∀ x ∈ S, f x = c) ∧
      #A ≤ #D * #(A.image fun x => x % (2^B)) ∧
      #D ≤ #S * #(D.image f) := by
  let g := fun x : ℕ => x % (2^B)
  obtain ⟨r,hr,hm⟩ := exists_max_image (A.image g)
    (fun i => #(A.filter fun x => g x = i)) (ha.image g)
  let D := A.filter fun x => g x = r
  have eq : ∀ x ∈ D, g x = r := fun _ h => (mem_filter.mp h).2
  have hd : D.Nonempty := by
    obtain ⟨x,hx,hg⟩ := mem_image.mp hr
    exact ⟨x,mem_filter.mpr ⟨hx,hg⟩⟩
  obtain ⟨c,_,hc⟩ := exists_max_image (D.image f)
    (fun i => #(D.filter fun x => f x = i)) (hd.image f)
  refine ⟨D,filter_subset _ _,D.filter (fun x => f x = c),filter_subset _ _,r,c,
    eq,?_,fun _ h => (mem_filter.mp h).2,
    card_le_mul_card_image A #D hm,card_le_mul_card_image D _ hc⟩
  intro x hx y hy h
  have same : x % (2^B) = y % (2^B) := (eq x hx).trans (eq y hy).symm
  have ax := Nat.mod_add_div x (2^B)
  have ay := Nat.mod_add_div y (2^B)
  have lt : x / (2^B) < y / (2^B) := by
    by_contra! hle
    have := Nat.mul_le_mul_left (2^B) hle
    omega
  have step := Nat.mul_le_mul_left (2^B) (show x / (2^B)+1 ≤ y / (2^B) from lt)
  rw [Nat.mul_add, Nat.mul_one] at step
  omega

/-- Exact earlier values on the selected paired progressions. -/
theorem prefix_pair (x B h t s : ℕ) (ht : t ≤ B) (hs : s ≤ B) :
    T₁^[t] (x+2^B*h) = T₁^[t] x + 3^(oddCount x t)*(2^(B-t)*h) ∧
    T₁^[s] (3*(x+2^B*h)) = T₁^[s] (3*x) + 3^(oddCount (3*x) s)*(2^(B-s)*(3*h)) := by
  constructor
  · have he : 2^B*h = 2^t*(2^(B-t)*h) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
    rw [he, iterate_add_two_pow_mul]
  · have he : 3*(x+2^B*h) = 3*x + 2^s*(2^(B-s)*(3*h)) := by
      rw [← mul_assoc (2^s), ← pow_add, Nat.add_sub_of_le hs]
      ring
    rw [he, iterate_add_two_pow_mul]


def xorAt (x i j : ℕ) : ℕ := (T₁^[i] x + T₁^[j] (3*x)) % 2

private theorem lower_stable (x m n i : ℕ) (h : i < n) :
    T₁^[i] (x + 2^n*m) % 2 = T₁^[i] x % 2 := by
  have he : x + 2^n*m ≡ x [MOD 2^n] := by unfold Nat.ModEq; simp
  exact congrFun (parityVector_eq_of_modEq he) ⟨i,h⟩

private theorem top_changes (x n m : ℕ) (hm : m % 2 = 1) :
    T₁^[n] (x + 2^n*m) % 2 ≠ T₁^[n] x % 2 := by
  rw [iterate_add_two_pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hm]
  norm_num
  omega

theorem unequal_lift (x i j : ℕ) (hne : i ≠ j) :
    xorAt (x + 2^(max i j)) i j ≠ xorAt x i j := by
  unfold xorAt
  rw [show 3*(x + 2^(max i j)) = 3*x + 2^(max i j)*3 by ring]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le]
    have a := lower_stable x 1 j i h
    rw [Nat.mul_one] at a
    have b := top_changes (3*x) j 3 (by decide)
    omega
  · rw [max_eq_left h.le]
    have a := lower_stable (3*x) 3 i j h
    have b := top_changes x i 1 (by decide)
    rw [Nat.mul_one] at b
    omega

end Collatz.PeriodEleven.Common
