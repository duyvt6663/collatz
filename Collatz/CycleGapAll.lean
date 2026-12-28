import Collatz.CycleGapGrid
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# All nontrivial cycles together

`Collatz.CycleGapGrid` bounds the reciprocals of the points of one nontrivial cycle of the shortcut map `T₁`,
and its gap `p log 2 - K log 3`. Its argument never uses that the points form a single cycle: it works for
any finite set that every `T₁^[m]` maps into itself injectively. Here it is applied to the points of any
finite family of nontrivial cycles, and so to all of them at once. If every positive integer below `2 ^ 40`
reaches one, then:

* `sum_inv_periodic_le`: the reciprocals of any finite set of periodic points above `2` sum to at most
  `1.358`;
* `summable_inv_periodic`, `tsum_inv_periodic_le`: the reciprocals of **all** periodic points above `2` form a
  convergent series, with sum at most `1.358`, however many nontrivial cycles there are;
* `gap_sum_periodic_le`: the terms `log (1 + 1 / (3 x))` over the odd members of such a set sum to at most
  `34/100`;
* `sum_corr_le`: the gaps `p log 2 - K log 3` of finitely many distinct nontrivial cycles sum to at most
  `34/100`.

`Collatz.CycleGapAllFloor40` states them with no hypothesis.

The statements for one cycle are the case of a single orbit. Nothing here says how many nontrivial cycles
there are; it bounds what all of them can weigh together.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleGapAll

open Finset Collatz.Cycles Collatz.CycleGap Collatz.CycleGapGrid

/-! ## Any finite set that `T₁` permutes -/

/-- The reciprocals of the members of a finite set of integers at least `2 ^ 40`, none a multiple of three,
that every `T₁^[m]` maps into itself injectively, sum to at most `1.358`. -/
theorem sum_inv_le_of_invariant {D : Finset ℕ} (hA : ∀ x ∈ D, 2 ^ 40 ≤ x) (h3 : ∀ x ∈ D, x % 3 ≠ 0)
    (hmap : ∀ m, ∀ x ∈ D, T₁^[m] x ∈ D) (hinj : ∀ m, Set.InjOn (T₁^[m]) (D : Set ℕ)) :
    ∑ x ∈ D, (1 : ℝ) / x ≤ 1358 / 1000 := by
  have hM : ∀ x ∈ D, x < 2 ^ D.sup id := by
    intro x hx
    have h1 : x ≤ D.sup id := le_sup (f := id) hx
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h1)
  rw [← recipBelow_eq_sum hM]
  have hgrid := recipBelow_200_le hA h3 hmap hinj
  rcases le_total (D.sup id) 200 with h | h
  · have := recipBelow_mono D h
    linarith
  · have h1 := recipBelow_le_add hmap hinj h
    have h2 := oct_series_le (D.sup id)
    linarith

/-- In a finite set of positive integers that `T₁` maps into itself injectively, the odd members carry at
most three quarters of the reciprocal sum. -/
theorem odd_part_le_of_invariant {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) (hmap : ∀ x ∈ D, T₁ x ∈ D)
    (hinj : Set.InjOn T₁ (D : Set ℕ)) :
    4 / 3 * ∑ x ∈ D, (if x % 2 = 1 then (1 : ℝ) / x else 0) ≤ ∑ x ∈ D, (1 : ℝ) / x := by
  have himg : D.image T₁ = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact hmap x hx
    · rw [card_image_of_injOn hinj]
  have hshift : ∑ x ∈ D, (1 : ℝ) / (T₁ x : ℕ) = ∑ x ∈ D, (1 : ℝ) / x := by
    conv_rhs => rw [← himg]
    rw [sum_image hinj]
  have hterm : ∀ x ∈ D, (1 : ℝ) / (T₁ x : ℕ) ≤
      2 * (1 / (x : ℝ)) - 4 / 3 * (if x % 2 = 1 then (1 : ℝ) / x else 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hpos x hx
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [cast_T₁_even he, if_neg (by omega), mul_zero, sub_zero]
      apply le_of_eq
      field_simp
    · rw [cast_T₁_odd ho, if_pos ho]
      have h1 : (1 : ℝ) / ((3 * (x : ℝ) + 1) / 2) = 2 / (3 * x + 1) := by
        field_simp
      have h2 : (2 : ℝ) / (3 * x + 1) ≤ 2 / (3 * x) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h3 : (2 : ℝ) / (3 * x) = 2 * (1 / x) - 4 / 3 * (1 / x) := by
        field_simp
        ring
      rw [h1]
      linarith
  have hsum := sum_le_sum hterm
  rw [hshift, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- For such a set, the terms `log (1 + 1 / (3 x))` over its odd members sum to at most `34/100`. -/
theorem gap_sum_le_of_invariant {D : Finset ℕ} (hA : ∀ x ∈ D, 2 ^ 40 ≤ x) (h3 : ∀ x ∈ D, x % 3 ≠ 0)
    (hmap : ∀ m, ∀ x ∈ D, T₁^[m] x ∈ D) (hinj : ∀ m, Set.InjOn (T₁^[m]) (D : Set ℕ)) :
    ∑ x ∈ D, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) ≤ 34 / 100 := by
  have hpos : ∀ x ∈ D, 0 < x := fun x hx => lt_of_lt_of_le (by positivity) (hA x hx)
  have h1 : ∑ x ∈ D, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0)
      ≤ 1 / 3 * ∑ x ∈ D, (if x % 2 = 1 then (1 : ℝ) / x else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · have hx0 : (0 : ℝ) < x := by exact_mod_cast hpos x hx
      have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) by positivity)
      have e : 1 / (3 * (x : ℝ)) = 1 / 3 * (1 / (x : ℝ)) := by
        field_simp
      linarith
    · rw [mul_zero]
  have h2 := odd_part_le_of_invariant hpos (fun x hx => by simpa using hmap 1 x hx)
    (by simpa using hinj 1)
  have h4 := sum_inv_le_of_invariant hA h3 hmap hinj
  linarith

/-! ## Periodic points -/

/-- A periodic point of `T₁` above `2`: a point of a nontrivial cycle. -/
def IsNontrivialPeriodic (x : ℕ) : Prop := 2 < x ∧ ∃ p, 0 < p ∧ T₁^[p] x = x

/-- Every `T₁^[m]` is injective on a set of periodic points. -/
lemma injOn_of_periodic {D : Finset ℕ} (hD : ∀ x ∈ D, ∃ p, 0 < p ∧ T₁^[p] x = x) (m : ℕ) :
    Set.InjOn (T₁^[m]) (D : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨p, hp, hpx⟩ := hD x (mem_coe.mp hx)
  obtain ⟨q, hq, hqy⟩ := hD y (mem_coe.mp hy)
  have hx' : T₁^[p * (q * m)] x = x := iterate_mul_eq hpx _
  have hy' : T₁^[q * (p * m)] y = y := iterate_mul_eq hqy _
  have hN : p * (q * m) = q * (p * m) := by ring
  have hm : m ≤ p * (q * m) :=
    (Nat.le_mul_of_pos_left m hq).trans (Nat.le_mul_of_pos_left _ hp)
  have h1 : T₁^[p * (q * m) - m] (T₁^[m] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, hx']
  have h2 : T₁^[p * (q * m) - m] (T₁^[m] y) = y := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, hN, hy']
  rw [← h1, ← h2, hxy]

/-- A period of `x`, when it has one. -/
noncomputable def period (x : ℕ) : ℕ :=
  open Classical in if h : ∃ p, 0 < p ∧ T₁^[p] x = x then Classical.choose h else 1

lemma period_spec {x : ℕ} (h : ∃ p, 0 < p ∧ T₁^[p] x = x) :
    0 < period x ∧ T₁^[period x] x = x := by
  unfold period
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The points of the cycles through the members of `C`. -/
noncomputable def orbits (C : Finset ℕ) : Finset ℕ := C.biUnion fun x => cyclePoints x (period x)

lemma subset_orbits {C : Finset ℕ} (hC : ∀ x ∈ C, IsNontrivialPeriodic x) : C ⊆ orbits C := by
  intro x hx
  obtain ⟨hp, _⟩ := period_spec (hC x hx).2
  exact mem_biUnion.mpr ⟨x, hx, mem_cyclePoints.mpr ⟨0, hp, rfl⟩⟩

/-- The four properties the grid needs, for the orbits of nontrivial periodic points. -/
lemma orbits_spec (hV : VerifiedBelow (2 ^ 40)) {C : Finset ℕ} (hC : ∀ x ∈ C, IsNontrivialPeriodic x) :
    (∀ y ∈ orbits C, 2 ^ 40 ≤ y) ∧ (∀ y ∈ orbits C, y % 3 ≠ 0) ∧
      (∀ m, ∀ y ∈ orbits C, T₁^[m] y ∈ orbits C) ∧ ∀ m, Set.InjOn (T₁^[m]) (orbits C : Set ℕ) := by
  have key : ∀ y ∈ orbits C, ∃ x ∈ C, 2 < x ∧ 0 < period x ∧ T₁^[period x] x = x ∧
      y ∈ cyclePoints x (period x) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
    obtain ⟨hp, hper⟩ := period_spec (hC x hx).2
    exact ⟨x, hx, (hC x hx).1, hp, hper, hyx⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hx2, hp, hper, hyx⟩ := key y hy
    obtain ⟨i, _, rfl⟩ := mem_cyclePoints.mp hyx
    exact cycle_elem_ge_of_verified hV hx2 hp hper i
  · intro y hy
    obtain ⟨x, _, hx2, hp, hper, hyx⟩ := key y hy
    obtain ⟨i, _, rfl⟩ := mem_cyclePoints.mp hyx
    exact iterate_mod_three_ne (by omega) hp hper i
  · intro m y hy
    obtain ⟨x, hx, _, hp, hper, hyx⟩ := key y hy
    exact mem_biUnion.mpr ⟨x, hx, cyclePoints_map hp hper m y hyx⟩
  · intro m
    refine injOn_of_periodic (fun y hy => ?_) m
    obtain ⟨x, _, _, hp, hper, hyx⟩ := key y hy
    exact ⟨period x, hp, cyclePoints_periodic hper hyx⟩

/-- **All cycles, reciprocals.** The reciprocals of any finite set of periodic points above `2` sum to at most
`1.358`. -/
theorem sum_inv_periodic_le (hV : VerifiedBelow (2 ^ 40)) {C : Finset ℕ}
    (hC : ∀ x ∈ C, IsNontrivialPeriodic x) : ∑ x ∈ C, (1 : ℝ) / x ≤ 1358 / 1000 := by
  obtain ⟨hA, h3, hmap, hinj⟩ := orbits_spec hV hC
  calc ∑ x ∈ C, (1 : ℝ) / x ≤ ∑ x ∈ orbits C, (1 : ℝ) / x :=
        sum_le_sum_of_subset_of_nonneg (subset_orbits hC) (fun x _ _ => by positivity)
    _ ≤ 1358 / 1000 := sum_inv_le_of_invariant hA h3 hmap hinj

/-- **All cycles, gaps.** The terms `log (1 + 1 / (3 x))` over the odd members of any finite set of periodic
points above `2` sum to at most `34/100`. -/
theorem gap_sum_periodic_le (hV : VerifiedBelow (2 ^ 40)) {C : Finset ℕ}
    (hC : ∀ x ∈ C, IsNontrivialPeriodic x) :
    ∑ x ∈ C, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) ≤ 34 / 100 := by
  obtain ⟨hA, h3, hmap, hinj⟩ := orbits_spec hV hC
  have hnn : ∀ x : ℕ, (0 : ℝ) ≤ if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0 := by
    intro x
    split_ifs
    · exact Real.log_nonneg (by
        have : (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) := by positivity
        linarith)
    · exact le_rfl
  calc ∑ x ∈ C, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0)
      ≤ ∑ x ∈ orbits C, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_orbits hC) (fun x _ _ => hnn x)
    _ ≤ 34 / 100 := gap_sum_le_of_invariant hA h3 hmap hinj

/-- The reciprocals of all periodic points above `2` form a convergent series. -/
theorem summable_inv_periodic (hV : VerifiedBelow (2 ^ 40)) :
    Summable fun x : {x : ℕ // IsNontrivialPeriodic x} => (1 : ℝ) / (x : ℕ) := by
  refine summable_of_sum_le (c := 1358 / 1000) (fun x => by positivity) fun s => ?_
  have h := sum_inv_periodic_le hV (C := s.map (Function.Embedding.subtype _)) (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.2)
  rwa [sum_map] at h

/-- **All cycles at once.** The reciprocals of all periodic points above `2` sum to at most `1.358`. -/
theorem tsum_inv_periodic_le (hV : VerifiedBelow (2 ^ 40)) :
    ∑' x : {x : ℕ // IsNontrivialPeriodic x}, (1 : ℝ) / (x : ℕ) ≤ 1358 / 1000 := by
  refine Real.tsum_le_of_sum_le (fun x => by positivity) fun s => ?_
  have h := sum_inv_periodic_le hV (C := s.map (Function.Embedding.subtype _)) (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.2)
  rwa [sum_map] at h

/-! ## Finitely many cycles -/

/-- **The gaps of distinct cycles.** For finitely many nontrivial cycles, given by a point `n i` and the
least period `p i` of each, no two the same cycle, the gaps `p log 2 - K log 3 = corr (n i) (p i)` sum to at
most `34/100`. -/
theorem sum_corr_le (hV : VerifiedBelow (2 ^ 40)) {ι : Type*} (s : Finset ι) (n p : ι → ℕ)
    (hn : ∀ i ∈ s, 2 < n i) (hp : ∀ i ∈ s, 0 < p i) (hper : ∀ i ∈ s, T₁^[p i] (n i) = n i)
    (hmin : ∀ i ∈ s, ∀ q, 0 < q → q < p i → T₁^[q] (n i) ≠ n i)
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k, T₁^[k] (n i) ≠ n j) :
    ∑ i ∈ s, corr (n i) (p i) ≤ 34 / 100 := by
  classical
  have hdisj : (s : Set ι).PairwiseDisjoint fun i => cyclePoints (n i) (p i) := by
    intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro x hxi hxj
    obtain ⟨a, _, rfl⟩ := mem_cyclePoints.mp hxi
    obtain ⟨b, hb, hab⟩ := mem_cyclePoints.mp hxj
    apply hne i hi j hj hij (p j - b + a)
    rw [Function.iterate_add_apply, ← hab, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hb.le, hper j hj]
  have hcorr : ∀ i ∈ s, corr (n i) (p i) = ∑ x ∈ cyclePoints (n i) (p i),
      (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) := by
    intro i hi
    rw [sum_cyclePoints (iterate_injOn_of_minimal (hper i hi) (hmin i hi))]
    rfl
  rw [sum_congr rfl hcorr, ← sum_biUnion hdisj]
  refine gap_sum_periodic_le hV fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  obtain ⟨a, _, rfl⟩ := mem_cyclePoints.mp hxi
  have hge := cycle_elem_ge_of_verified hV (hn i hi) (hp i hi) (hper i hi) a
  refine ⟨lt_of_lt_of_le (by norm_num) hge, p i, hp i hi, ?_⟩
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper i hi]

end CycleGapAll
end Collatz
