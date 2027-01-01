import Collatz.PeriodElevenCommon

/-!
# Repeated shifts and equal endpoint increments

A finite shift estimate excludes a prescribed set of distances.
At one date and rank, a narrow correction interval gives equality
of integer increments on all parallel edges.
-/

namespace Collatz.PeriodEleven.Repeat

open Finset Collatz.Affine Collatz.Cycles

def starts (A : Finset ℕ) (j : ℕ) := A.filter fun x => x+j ∈ A

/-- Use N blocks of length L. Include zero in the forbidden set F. -/
theorem shift_bound (A F : Finset ℕ) (N L R : ℕ) (hL : 0 < L)
    (bound : ∀ x ∈ A, x < N*L)
    (small : ∀ j ∈ range L \ F, #(starts A j) ≤ R) :
    #A ≤ (#F+1)*N + L*R := by
  let G := range L \ F
  let U := G.biUnion (starts A)
  let B := A \ U
  have hU : #U ≤ L*R := by
    refine (card_biUnion_le).trans ?_
    have ht : ∑ j ∈ G, #(starts A j) ≤ ∑ _j ∈ G, R :=
      sum_le_sum fun j hj => small j hj
    refine ht.trans ?_
    rw [sum_const, smul_eq_mul]
    have hs : G ⊆ range L := sdiff_subset
    exact Nat.mul_le_mul_right _ ((card_le_card hs).trans (by simp))
  have hB : #B ≤ (#F+1)*N := by
    conv_rhs => rw [← card_range N]
    refine card_le_mul_card_image_of_maps_to (f := fun x => x / L) ?_ _ ?_
    · intro x hx
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (bound x (mem_sdiff.mp hx).1))
    · intro i _hi
      let S := B.filter (fun x => x / L = i)
      change #S ≤ #F+1
      rcases S.eq_empty_or_nonempty with h0|h
      · simp [h0]
      let x := S.min' h
      have hx : x ∈ S := S.min'_mem h
      obtain ⟨hxB,hxi⟩ := mem_filter.mp hx
      obtain ⟨hxA,hxU⟩ := mem_sdiff.mp hxB
      have hc : S ⊆ insert x (F.image (fun j => x+j)) := by
        intro y hy
        have le : x ≤ y := S.min'_le y hy
        obtain ⟨hyB,hyi⟩ := mem_filter.mp hy
        have hlo : i*L ≤ x := hxi ▸ Nat.div_mul_le_self x L
        have hhi : y < (i+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hhi
        have he : x + (y-x) = y := by omega
        have hf : y-x ∈ F := by
          by_contra hn
          apply hxU
          refine mem_biUnion.mpr ⟨y-x, mem_sdiff.mpr ⟨mem_range.mpr (by omega), hn⟩,
            mem_filter.mpr ⟨hxA, ?_⟩⟩
          rw [he]
          exact (mem_sdiff.mp hyB).1
        exact mem_insert_of_mem (mem_image.mpr ⟨y-x,hf,he⟩)
      exact (card_le_card hc).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
        (show #(F.image fun j => x+j) ≤ #F from card_image_le) _))
  have sub : A ⊆ B ∪ U := fun x hx => by
    by_cases hu : x ∈ U
    · exact mem_union_right _ hu
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hu⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hB hU))

/-- Equal displacements on two edges, common date and rank, errors in a
common bin of width less than half an output unit. -/
theorem equal_increments {x y v w t k a : ℕ}
    (gap : y+v = w+x)
    (rank : ∀ u ∈ ({x,y,v,w} : Finset ℕ), oddCount u t = k)
    (err : ∀ u ∈ ({x,y,v,w} : Finset ℕ),
        a ≤ 2*numer u t ∧ 2*numer u t < a+2^t) :
    T₁^[t] y + T₁^[t] v = T₁^[t] w + T₁^[t] x := by
  have pair (i j : ℕ) (hi : i ∈ ({x,y,v,w} : Finset ℕ))
      (hj : j ∈ ({x,y,v,w} : Finset ℕ)) :
      3^k*(i+j)+a ≤ 2^t*(T₁^[t] i + T₁^[t] j) ∧
      2^t*(T₁^[t] i + T₁^[t] j) < 3^k*(i+j)+a+2^t := by
    have ei := err i hi
    have ej := err j hj
    rw [mul_add (2^t), two_pow_mul_iterate, two_pow_mul_iterate, rank i hi, rank j hj,
      mul_add (3^k)]
    omega
  have h := pair y v (by simp) (by simp)
  have g := pair w x (by simp) (by simp)
  rw [gap] at h
  have eq (u r b : ℕ) (lo : b ≤ 2^t*u) (up : 2^t*r < b+2^t) : r ≤ u := by
    by_contra! lt
    have hl := Nat.mul_le_mul_left (2^t) (show u+1 ≤ r from lt)
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega
  exact le_antisymm (eq _ _ _ g.1 h.2) (eq _ _ _ h.1 g.2)

private theorem lower_stable (x m n i : ℕ) (h : i < n) :
    T₁^[i] (x + 2^n*m) % 2 = T₁^[i] x % 2 := by
  have he : x + 2^n*m ≡ x [MOD 2^n] := by unfold Nat.ModEq; simp
  exact congrFun (parityVector_eq_of_modEq he) ⟨i,h⟩

private theorem top_changes (x n m : ℕ) (hm : m % 2 = 1) :
    T₁^[n] (x + 2^n*m) % 2 ≠ T₁^[n] x % 2 := by
  rw [iterate_add_two_pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hm]
  norm_num
  omega

/-- The two starting points may have arbitrary odd steps in the lift. -/
theorem lift_xor (x y a b i j : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) (hne : i ≠ j) :
    (T₁^[i] (x+2^(max i j)*a) + T₁^[j] (y+2^(max i j)*b)) % 2 ≠
      (T₁^[i] x + T₁^[j] y) % 2 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le]
    have l := lower_stable x a j i h
    have r := top_changes y j b hb
    omega
  · rw [max_eq_left h.le]
    have r := lower_stable y b i j h
    have l := top_changes x i a ha
    omega

/-- Common time and rank, input displacement under half a unit after
scaling, and corrections in a common half-unit bin force equality. -/
theorem collapse {x y t k a : ℕ}
    (hx : oddCount x t = k) (hy : oddCount y t = k)
    (dx : 2*(3^k*x) < 2*(3^k*y) + 2^t)
    (dy : 2*(3^k*y) < 2*(3^k*x) + 2^t)
    (ex : a ≤ 2*numer x t ∧ 2*numer x t < a+2^t)
    (ey : a ≤ 2*numer y t ∧ 2*numer y t < a+2^t) :
    T₁^[t] x = T₁^[t] y := by
  have h1 := two_pow_mul_iterate x t
  have h2 := two_pow_mul_iterate y t
  rw [hx] at h1
  rw [hy] at h2
  rcases lt_trichotomy (T₁^[t] x) (T₁^[t] y) with h|e|h
  · have l := Nat.mul_le_mul_left (2^t) (show T₁^[t] x + 1 ≤ T₁^[t] y from h)
    rw [Nat.mul_add, Nat.mul_one] at l
    omega
  · exact e
  · have l := Nat.mul_le_mul_left (2^t) (show T₁^[t] y + 1 ≤ T₁^[t] x from h)
    rw [Nat.mul_add, Nat.mul_one] at l
    omega

/-- The second common record gives a genuine synchronized meeting of
the earlier endpoints, with their remaining odd counts equal. -/
theorem remaining_agreement {x y t r : ℕ}
    (h : oddCount x t = oddCount y t)
    (hc : oddCount x (t+r) = oddCount y (t+r))
    (he : T₁^[t+r] x = T₁^[t+r] y) :
    T₁^[r] (T₁^[t] x) = T₁^[r] (T₁^[t] y) ∧
    oddCount (T₁^[t] x) r = oddCount (T₁^[t] y) r := by
  rw [oddCount_add, oddCount_add, h] at hc
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply] at he
  exact ⟨he, Nat.add_left_cancel hc⟩


end Collatz.PeriodEleven.Repeat
