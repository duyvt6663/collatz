import Collatz.Statements
import Collatz.Affine
import Mathlib.Data.Fintype.Perm

/-!
# Conditional Uniform Permutation Spoiling on 1D Stretches and Forward-Closed Union Contact Persistence (`W1727`)

Machine-checked Lean `v4.33.1` formalization of the probabilistic, dynamical, and finite-witness
backbone of **W1727** (*"Separating actual comparisons by rearranging whole stretches"*, TK441,
answering `#13120` on `N4394`):

1. **§3. Forward-Closed Union Contact Persistence & Tag-Free Union Bounds**:
   - `ForwardClosed`, `forwardClosed_iff_image_subset`, `iterate_mem_of_le_of_forwardClosed`,
     `exists_le_iterate_mem_iff`, `exists_le_iterate_mem_iff_of_image_subset`:
     when `U : Set α` is forward-closed under `f : α → α` (`∀ x ∈ U, f x ∈ U`, equivalently
     `f '' U ⊆ U`), hitting `U` at any step `s ≤ t₀` is equivalent to membership at the single
     horizon `f^[t₀] x ∈ U`.
   - `filter_exists_le_iterate_mem_eq` & `card_filter_exists_le_iterate_mem_eq`:
     on any finite carrier `Ω : Finset α`, the count of starts hitting `U` at some `s ≤ t₀` equals
     the single-date count `#(Ω.filter (fun x => f^[t₀] x ∈ U))`, avoiding any `(t₀ + 1)` union-bound
     blowup across time steps.
   - `exists_le_iterate_mem_biUnion_iff` & `card_filter_exists_le_iterate_mem_biUnion_le`:
     tag-free worst-case union bound across `M` forward-closed target sets `U₀, …, U_{M-1}`, plus
     `sum_card_tag_contacts_le_single_date_union` (`W1727` §3 Eq. (5) disjoint-tag-cell union
     compression) and automatic forward-closure of forward orbit unions (`forwardClosed_orbitSet`,
     `forwardClosed_biUnion_orbitSet`).

2. **§4. Local `H`-Row Piece Conditional Uniform Permutation Spoiling & Multi-Piece Linearity**:
   - `spoiling_hazard_mul_le_nat`, `conditional_hazard_le_two_mul`, `sum_conditional_hazard_le`:
     conditional sampling-without-replacement hazard bounds `(F_c : ℚ) / (n_c - r) ≤ 2 * F_c / n_c`
     for `r < H` with `2 * H ≤ n_c`, and `H`-step sum bound `≤ 2 * H * F_c / n_c`.
   - `permFiber_bad_prob_eq` & `permFiber_bad_prob_le_two_mul`:
     exact conditional probability on `Equiv.Perm (Fin n_c)` after revealing any set `S` of
     `< H` positions in the same `H`-row piece (`2 * H ≤ n_c`).
   - `uniform_perm_slot_bad_prob`, `uniform_perm_slot_bad_card_mul`,
     `uniform_perm_expected_bad_hits`, `uniform_perm_expected_bad_hits_of_card`,
     `uniform_perm_union_bad_prob_le`, `uniform_perm_union_bad_prob_le_of_card`:
     exact uniform-permutation marginal identity `#B / n_c`, `H`-slot expected bad-hit count
     `H * #B / n_c`, and union spoiling bound `≤ H * #B / n_c`.
   - `expectation_sum_pieces`, `exists_sample_le_expectation_sum`, `indicator_union_bound_pieces`:
     multi-piece linearity of expectation, first-moment realization, and Markov/indicator union
     bound across pieces `c ∈ C` with **no** inter-piece independence assumption.

3. **§7. In-Kernel Certificate (`decide +kernel`) of the Level-18 5-Column Stretch-Exchange Witness**:
   - `w1727_exponent_inequalities`: exact rational exponent inequalities of `W1727` §§2–4, §6
     at `e = 1 / 256`.
   - Linear-time `traceT₁`, `firstEntry`, `prefixThroughCap` with exact semantic equivalence to
     `T₁^[t]` and `Cycles.oddCount` (`traceT₁_eq`, `firstEntry_spec`, `prefixThroughCap_spec`).
   - `w1727Level18WitnessCheck_true` (`decide +kernel`) and semantic theorems for the concrete
     level-18 (`2^18 ≤ n < 2^19`) 5-column rows `[282837, 313894, 348371, 386636, 429095]` and
     `[280582, 311370, 345568, 383258, 425363]` under 3-column interior stretch exchange.
-/

namespace Collatz
namespace PermutationStretches

open Finset

/-! ## §1. Forward-Closed Union Contact Persistence & Tag-Free Union Bounds (`W1727` §3) -/

/-- A subset `U : Set α` is forward-closed under `f : α → α` if `f` maps `U` into `U`. -/
def ForwardClosed {α : Type*} (f : α → α) (U : Set α) : Prop :=
  ∀ x ∈ U, f x ∈ U

/-- Pointwise forward-closure `∀ x ∈ U, f x ∈ U` is equivalent to `f '' U ⊆ U`. -/
theorem forwardClosed_iff_image_subset {α : Type*} {f : α → α} {U : Set α} :
    ForwardClosed f U ↔ f '' U ⊆ U := by
  constructor
  · intro hU y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hU x hx
  · intro hU x hx
    exact hU ⟨x, hx, rfl⟩

/-- Any number of additional steps preserves membership in a forward-closed set. -/
lemma iterate_add_mem_of_forwardClosed {α : Type*} {f : α → α} {U : Set α}
    (hU : ∀ x ∈ U, f x ∈ U) :
    ∀ (k : ℕ) {y : α}, y ∈ U → f^[k] y ∈ U
  | 0, _, hy => hy
  | k + 1, _, hy => by
      rw [Function.iterate_succ_apply']
      exact hU _ (iterate_add_mem_of_forwardClosed hU k hy)

/-- **Monotonicity of Contact with a Forward-Closed Set.**
If `U` is forward-closed under `f` and `s ≤ t`, then `f^[s] x ∈ U` implies `f^[t] x ∈ U`. -/
theorem iterate_mem_of_le_of_forwardClosed {α : Type*} {f : α → α} {U : Set α}
    (hU : ∀ x ∈ U, f x ∈ U) {s t : ℕ} (hst : s ≤ t) {x : α} (hx : f^[s] x ∈ U) :
    f^[t] x ∈ U := by
  have ht : t = (t - s) + s := (Nat.sub_add_cancel hst).symm
  rw [ht, Function.iterate_add_apply]
  exact iterate_add_mem_of_forwardClosed hU (t - s) hx

/-- **Forward-Closed Contact Persistence Equivalence (`W1727` §3).**
For any set `U` forward-closed under `f` (`∀ x ∈ U, f x ∈ U`), hitting `U` at some time `s ≤ t₀`
is equivalent to being in `U` at the single horizon `t₀`. -/
theorem exists_le_iterate_mem_iff {α : Type*} {f : α → α} {U : Set α}
    (hU : ∀ x ∈ U, f x ∈ U) (t₀ : ℕ) (x : α) :
    (∃ s ≤ t₀, f^[s] x ∈ U) ↔ f^[t₀] x ∈ U := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    exact iterate_mem_of_le_of_forwardClosed hU hs hmem
  · intro hmem
    exact ⟨t₀, le_refl t₀, hmem⟩

/-- Image-inclusion (`f '' U ⊆ U`) form of `exists_le_iterate_mem_iff`. -/
theorem exists_le_iterate_mem_iff_of_image_subset {α : Type*} {f : α → α} {U : Set α}
    (hU : f '' U ⊆ U) (t₀ : ℕ) (x : α) :
    (∃ s ≤ t₀, f^[s] x ∈ U) ↔ f^[t₀] x ∈ U :=
  exists_le_iterate_mem_iff (forwardClosed_iff_image_subset.mpr hU) t₀ x

/-- Exact `Finset.filter` identity for hitting a forward-closed set by horizon `t₀`. -/
theorem filter_exists_le_iterate_mem_eq {α : Type*} {f : α → α} {U : Set α}
    (hU : ∀ x ∈ U, f x ∈ U) (Ω : Finset α) (t₀ : ℕ) :
    open Classical in
    Ω.filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ U) = Ω.filter (fun x => f^[t₀] x ∈ U) := by
  classical
  refine filter_congr fun x _ => ?_
  exact exists_le_iterate_mem_iff hU t₀ x

/-- **Single-Time `Finset` Cardinality Persistence Corollary (`W1727` §3).**
On any finite carrier `Ω : Finset α`, the count of `x ∈ Ω` ever hitting a forward-closed set `U`
at some `s ≤ t₀` equals the single-date count `#(Ω.filter (fun x => f^[t₀] x ∈ U))`, eliminating
any `(t₀ + 1)` union-bound factor across time steps. -/
theorem card_filter_exists_le_iterate_mem_eq {α : Type*} {f : α → α} {U : Set α}
    (hU : ∀ x ∈ U, f x ∈ U) (Ω : Finset α) (t₀ : ℕ) :
    open Classical in
    (Ω.filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ U)).card =
      (Ω.filter (fun x => f^[t₀] x ∈ U)).card := by
  classical
  exact congrArg Finset.card (filter_exists_le_iterate_mem_eq hU Ω t₀)

/-- Full forward trajectory `{f^[k] z | k : ℕ}` starting at `z` (start included). -/
def orbitSet {α : Type*} (f : α → α) (z : α) : Set α :=
  {y | ∃ k : ℕ, f^[k] z = y}

/-- Every full forward trajectory is forward-closed under `f`. -/
theorem forwardClosed_orbitSet {α : Type*} (f : α → α) (z : α) :
    ForwardClosed f (orbitSet f z) := by
  rintro y ⟨k, rfl⟩
  exact ⟨k + 1, Function.iterate_succ_apply' f k z⟩

/-- Any union of full forward trajectories (`W1727` §3 Eq. (4)) is forward-closed under `f`. -/
theorem forwardClosed_biUnion_orbitSet {α : Type*} (f : α → α) (S : Set α) :
    ForwardClosed f (⋃ z ∈ S, orbitSet f z) := by
  intro y hy
  rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hyz⟩
  exact Set.mem_iUnion₂.mpr ⟨z, hz, forwardClosed_orbitSet f z y hyz⟩

/-- A bounded union `⋃ j < M, U j` of forward-closed sets is forward-closed. -/
theorem forwardClosed_biUnion_lt {α : Type*} {f : α → α} (M : ℕ) (U : ℕ → Set α)
    (hU : ∀ j < M, ∀ x ∈ U j, f x ∈ U j) :
    ForwardClosed f (⋃ j < M, U j) := by
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
  exact Set.mem_iUnion₂.mpr ⟨j, hj, hU j hj x hxj⟩

/-- **Tag-Free Multi-Target Contact Persistence Equivalence (`W1727` §3).**
For `M` forward-closed target sets `U₀, …, U_{M-1}`, hitting `⋃ j < M, U j` at some step `s ≤ t₀`
is equivalent to `∃ j < M, f^[t₀] x ∈ U j` at the single horizon `t₀`. -/
theorem exists_le_iterate_mem_biUnion_iff {α : Type*} {f : α → α} (M : ℕ) (U : ℕ → Set α)
    (hU : ∀ j < M, ∀ x ∈ U j, f x ∈ U j) (t₀ : ℕ) (x : α) :
    (∃ s ≤ t₀, f^[s] x ∈ ⋃ j < M, U j) ↔ ∃ j < M, f^[t₀] x ∈ U j := by
  rw [exists_le_iterate_mem_iff (forwardClosed_biUnion_lt M U hU) t₀ x]
  simp only [Set.mem_iUnion, exists_prop]

/-- **Tag-Free Worst-Case Multi-Target Union Bound (`W1727` §3).**
For `M` forward-closed target sets `U₀, …, U_{M-1}`, the number of `x ∈ Ω` hitting `⋃ j < M, U j`
at any time `s ≤ t₀` is at most `∑_{j < M} #(Ω.filter (fun x => f^[t₀] x ∈ U j))` (with no factor
of `t₀ + 1`). -/
theorem card_filter_exists_le_iterate_mem_biUnion_le {α : Type*} {f : α → α}
    (Ω : Finset α) (M : ℕ) (U : ℕ → Set α)
    (hU : ∀ j < M, ∀ x ∈ U j, f x ∈ U j) (t₀ : ℕ) :
    open Classical in
    (Ω.filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ ⋃ j < M, U j)).card ≤
      ∑ j ∈ Finset.range M, (Ω.filter (fun x => f^[t₀] x ∈ U j)).card := by
  classical
  have hrew :
      Ω.filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ ⋃ j < M, U j) =
        (Finset.range M).biUnion (fun j => Ω.filter (fun x => f^[t₀] x ∈ U j)) := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_range,
      exists_le_iterate_mem_biUnion_iff M U hU t₀ x]
    exact ⟨fun ⟨hx, j, hj, hmem⟩ => ⟨j, hj, hx, hmem⟩,
      fun ⟨j, hj, hx, hmem⟩ => ⟨hx, j, hj, hmem⟩⟩
  rw [hrew]
  exact card_biUnion_le

/-- **`W1727` §3 Eq. (5) Disjoint-Tag-Cell Union Compression.**
When pairwise disjoint tag cells `Ω_tag c ⊆ Ω` (`c < M`) each test contact up to time `t₀` against
their own forward-closed maximizing forbidden family `U c`, the sum of contacting counts `∑_{c < M} F_c`
is bounded by a **single** single-date contact count against the combined union `⋃ j < M, U j`. -/
theorem sum_card_tag_contacts_le_single_date_union {α : Type*} {f : α → α}
    (Ω : Finset α) (M : ℕ) (Ω_tag : ℕ → Finset α) (U : ℕ → Set α)
    (hsub : ∀ c < M, Ω_tag c ⊆ Ω)
    (hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint Ω_tag)
    (hU : ∀ c < M, ∀ x ∈ U c, f x ∈ U c) (t₀ : ℕ) :
    open Classical in
    ∑ c ∈ Finset.range M, (Ω_tag c |>.filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ U c)).card ≤
      (Ω.filter (fun x => f^[t₀] x ∈ ⋃ j < M, U j)).card := by
  classical
  let hitTag : ℕ → Finset α := fun c => (Ω_tag c).filter (fun x => ∃ s ≤ t₀, f^[s] x ∈ U c)
  have hdisj_hit : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint hitTag := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (hdisj hc₁ hc₂ hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_biUnion hdisj_hit]
  refine card_le_card ?_
  intro x hx
  rw [mem_biUnion] at hx
  rcases hx with ⟨c, hc_range, hx_hit⟩
  have hc_lt : c < M := mem_range.mp hc_range
  rcases mem_filter.mp hx_hit with ⟨hx_cell, hs_hit⟩
  have hxt₀ : f^[t₀] x ∈ U c := (exists_le_iterate_mem_iff (hU c hc_lt) t₀ x).mp hs_hit
  exact mem_filter.mpr ⟨hsub c hc_lt hx_cell, Set.mem_iUnion₂.mpr ⟨c, hc_lt, hxt₀⟩⟩

/-! ## §2. Local `H`-Row Piece Conditional Uniform Permutation Spoiling & Multi-Piece Linearity (`W1727` §4) -/

/-- Cleared integer form of the conditional sampling-without-replacement hazard bound when
`2 * r ≤ n_c`. -/
theorem spoiling_hazard_mul_le_nat (F_c n_c r : ℕ) (hr : 2 * r ≤ n_c) :
    F_c * n_c ≤ 2 * F_c * (n_c - r) := by
  have hn : n_c ≤ 2 * (n_c - r) := by omega
  calc F_c * n_c
      ≤ F_c * (2 * (n_c - r)) := Nat.mul_le_mul_left F_c hn
    _ = 2 * F_c * (n_c - r) := by ring

/-- **Exact Conditional Hazard Upper Bound at Step `r < H` (`2 * H ≤ n_c`, `W1727` §4).**
After `r < H` survival/reveal steps inside an `H`-row piece of a tag with `2 * H ≤ n_c` stretches,
at least `n_c - r > n_c / 2` stretches remain, so `(F_c : ℚ) / (n_c - r) ≤ 2 * F_c / n_c`. -/
theorem conditional_hazard_le_two_mul {F_c n_c H r : ℕ} (hr : r < H) (hH : 2 * H ≤ n_c) :
    (F_c : ℚ) / ((n_c - r : ℕ) : ℚ) ≤ 2 * (F_c : ℚ) / (n_c : ℚ) := by
  have hnc_pos : (0 : ℚ) < (n_c : ℚ) := by exact_mod_cast (by omega : 0 < n_c)
  have hrem_pos : (0 : ℚ) < ((n_c - r : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n_c - r)
  rw [div_le_div_iff₀ hrem_pos hnc_pos]
  exact_mod_cast spoiling_hazard_mul_le_nat F_c n_c r (by omega)

/-- **`H`-Step Union / Sum Conditional Spoiling Bound (`W1727` §4).**
For `2 * H ≤ n_c`, summing the conditional step hazards across `r ∈ Finset.range H` is bounded by
`2 * H * F_c / n_c`. -/
theorem sum_conditional_hazard_le {F_c n_c H : ℕ} (hH : 2 * H ≤ n_c) :
    ∑ r ∈ Finset.range H, (F_c : ℚ) / ((n_c - r : ℕ) : ℚ) ≤
      2 * (H : ℚ) * (F_c : ℚ) / (n_c : ℚ) := by
  calc ∑ r ∈ Finset.range H, (F_c : ℚ) / ((n_c - r : ℕ) : ℚ)
      ≤ ∑ _r ∈ Finset.range H, (2 * (F_c : ℚ) / (n_c : ℚ)) :=
        sum_le_sum fun r hr => conditional_hazard_le_two_mul (mem_range.mp hr) hH
    _ = (H : ℚ) * (2 * (F_c : ℚ) / (n_c : ℚ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ = 2 * (H : ℚ) * (F_c : ℚ) / (n_c : ℚ) := by ring

/-! ### Exact Uniform-Permutation Marginal & Conditional Fiber Identities on `Equiv.Perm (Fin n_c)` -/

/-- The conditioned fiber of permutations `σ : Equiv.Perm (Fin n)` matching a revealed partial
assignment `f` on `S : Finset (Fin n)`. -/
def permFiber {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ s ∈ S, σ s = f s)

lemma permFiber_apply_notMem_image {n : ℕ} {S : Finset (Fin n)} {f : Fin n → Fin n}
    {p : Fin n} (hp : p ∉ S) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ permFiber S f) :
    σ p ∉ S.image f := by
  intro hmem
  rcases mem_image.mp hmem with ⟨s, hs, hfs⟩
  have hσs : σ s = f s := (mem_filter.mp hσ).2 s hs
  have hsp : s = p := σ.injective (hσs.trans hfs)
  exact hp (hsp ▸ hs)

/-- Involutive property `(Equiv.swap y y') ((Equiv.swap y y') z) = z`. -/
lemma swap_swap_self {α : Type*} [DecidableEq α] (y y' z : α) :
    Equiv.swap y y' (Equiv.swap y y' z) = z := by
  by_cases h1 : z = y
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h2 : z = y'
    · subst h2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Conditional Symmetry Without Replacement on `Equiv.Perm (Fin n)`.**
For any unrevealed position `p ∉ S` and any two unrevealed target values `y, y' ∉ S.image f`,
post-composing with `Equiv.swap y y'` bijects `{σ ∈ permFiber S f | σ p = y}` onto
`{σ ∈ permFiber S f | σ p = y'}`. -/
lemma card_permFiber_eq_of_notMem_image {n : ℕ} {S : Finset (Fin n)} {f : Fin n → Fin n}
    (p : Fin n) {y y' : Fin n}
    (hy : y ∉ S.image f) (hy' : y' ∉ S.image f) :
    ((permFiber S f).filter (fun σ => σ p = y)).card =
      ((permFiber S f).filter (fun σ => σ p = y')).card := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap y y'
  have hfix : ∀ z ∈ S.image f, τ z = z := by
    intro z hz
    have hzy : z ≠ y := fun h => hy (h ▸ hz)
    have hzy' : z ≠ y' := fun h => hy' (h ▸ hz)
    exact Equiv.swap_apply_of_ne_of_ne hzy hzy'
  refine card_bij (fun σ _ => σ.trans τ) ?_ ?_ ?_
  · intro σ hσ
    rcases mem_filter.mp hσ with ⟨hσ_fib, hσ_p⟩
    have hfib' : σ.trans τ ∈ permFiber S f := by
      refine mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩
      have hσs : σ s = f s := (mem_filter.mp hσ_fib).2 s hs
      change τ (σ s) = f s
      rw [hσs]
      exact hfix (f s) (mem_image_of_mem f hs)
    refine mem_filter.mpr ⟨hfib', ?_⟩
    change τ (σ p) = y'
    rw [hσ_p]
    exact Equiv.swap_apply_left y y'
  · intro σ₁ _ σ₂ _ heq
    exact Equiv.ext fun x => τ.injective (Equiv.congr_fun heq x)
  · intro σ' hσ'
    rcases mem_filter.mp hσ' with ⟨hσ'_fib, hσ'_p⟩
    let σ : Equiv.Perm (Fin n) := σ'.trans τ
    have hfib : σ ∈ permFiber S f := by
      refine mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩
      have hσ's : σ' s = f s := (mem_filter.mp hσ'_fib).2 s hs
      change τ (σ' s) = f s
      rw [hσ's]
      exact hfix (f s) (mem_image_of_mem f hs)
    have hp_eq : σ p = y := by
      change τ (σ' p) = y
      rw [hσ'_p]
      exact Equiv.swap_apply_right y y'
    refine ⟨σ, mem_filter.mpr ⟨hfib, hp_eq⟩, ?_⟩
    exact Equiv.ext fun x => swap_swap_self y y' (σ' x)

lemma card_permFiber_filter_mem_eq_sum {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n) (T : Finset (Fin n)) :
    ((permFiber S f).filter (fun σ => σ p ∈ T)).card =
      ∑ y ∈ T, ((permFiber S f).filter (fun σ => σ p = y)).card := by
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint
      (fun y => (permFiber S f).filter (fun σ => σ p = y)) := by
    intro y₁ _ y₂ _ hne A hA₁ hA₂ σ hσ
    have h₁ : σ p = y₁ := (mem_filter.mp (hA₁ hσ)).2
    have h₂ : σ p = y₂ := (mem_filter.mp (hA₂ hσ)).2
    exact False.elim (hne (h₁.symm.trans h₂))
  have hbi : (permFiber S f).filter (fun σ => σ p ∈ T) =
      T.biUnion (fun y => (permFiber S f).filter (fun σ => σ p = y)) := by
    ext σ
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hfib, hmem⟩ => ⟨σ p, hmem, hfib, rfl⟩,
      fun ⟨y, hy, hfib, hpy⟩ => ⟨hfib, hpy ▸ hy⟩⟩
  rw [hbi, card_biUnion hdisj]

/-- **Exact Conditional Bad-Target Probability Under Sampling Without Replacement (`W1727` §4).**
Conditioned on any nonempty consistent fiber `permFiber S f` (`σ s = f s` for `s ∈ S`) and any
unrevealed position `p ∉ S`, the exact fraction of permutations in `permFiber S f` mapping `p` into
a target set `B` equals `#(B \ S.image f) / (n_c - #S)`. -/
theorem permFiber_bad_prob_eq {n_c : ℕ} {S : Finset (Fin n_c)} {f : Fin n_c → Fin n_c}
    (hfib : (permFiber S f).Nonempty) {p : Fin n_c} (hp : p ∉ S) (B : Finset (Fin n_c)) :
    (((permFiber S f).filter (fun σ => σ p ∈ B)).card : ℚ) / ((permFiber S f).card : ℚ) =
      ((B \ S.image f).card : ℚ) / ((n_c - S.card : ℕ) : ℚ) := by
  rcases hfib with ⟨σ₀, hσ₀⟩
  let y₀ : Fin n_c := σ₀ p
  have hy₀_not : y₀ ∉ S.image f := permFiber_apply_notMem_image hp hσ₀
  let c₀ : ℕ := ((permFiber S f).filter (fun σ => σ p = y₀)).card
  have hc₀_pos : 0 < c₀ :=
    card_pos.mpr ⟨σ₀, mem_filter.mpr ⟨hσ₀, rfl⟩⟩
  have hinj_f : Set.InjOn f (S : Set (Fin n_c)) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have h1 : σ₀ s₁ = f s₁ := (mem_filter.mp hσ₀).2 s₁ hs₁
    have h2 : σ₀ s₂ = f s₂ := (mem_filter.mp hσ₀).2 s₂ hs₂
    exact σ₀.injective (h1.trans (hfeq.trans h2.symm))
  have himg_card : (S.image f).card = S.card := card_image_of_injOn hinj_f
  let U_rem : Finset (Fin n_c) := Finset.univ \ S.image f
  have hU_card : U_rem.card = n_c - S.card := by
    dsimp [U_rem]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, himg_card]
  have hfib_eq_U : (permFiber S f).filter (fun σ => σ p ∈ U_rem) = permFiber S f := by
    refine filter_true_of_mem fun σ hσ => ?_
    exact mem_sdiff.mpr ⟨mem_univ _, permFiber_apply_notMem_image hp hσ⟩
  have hcard_fib : (permFiber S f).card = (n_c - S.card) * c₀ := by
    rw [← hfib_eq_U, card_permFiber_filter_mem_eq_sum]
    have hconst : ∀ y ∈ U_rem, ((permFiber S f).filter (fun σ => σ p = y)).card = c₀ := by
      intro y hy
      exact card_permFiber_eq_of_notMem_image p (mem_sdiff.mp hy).2 hy₀_not
    rw [sum_congr rfl hconst, sum_const, hU_card, smul_eq_mul]
  have hB_eq_sdiff :
      (permFiber S f).filter (fun σ => σ p ∈ B) =
        (permFiber S f).filter (fun σ => σ p ∈ B \ S.image f) := by
    refine filter_congr fun σ hσ => ?_
    have hnot : σ p ∉ S.image f := permFiber_apply_notMem_image hp hσ
    simp only [mem_sdiff, hnot, not_false_eq_true, and_true]
  have hcard_bad :
      ((permFiber S f).filter (fun σ => σ p ∈ B)).card = (B \ S.image f).card * c₀ := by
    rw [hB_eq_sdiff, card_permFiber_filter_mem_eq_sum]
    have hconst : ∀ y ∈ B \ S.image f,
        ((permFiber S f).filter (fun σ => σ p = y)).card = c₀ := by
      intro y hy
      exact card_permFiber_eq_of_notMem_image p (mem_sdiff.mp hy).2 hy₀_not
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hc₀_ne : (c₀ : ℚ) ≠ 0 := by exact_mod_cast hc₀_pos.ne'
  rw [hcard_bad, hcard_fib]
  push_cast
  exact mul_div_mul_right _ _ hc₀_ne

/-- **Exact `W1727` §4 Conditional Sampling-Without-Replacement Spoiling Bound (`2 * F_c / n_c`).**
Revealing `< H` assignments inside an `H`-row piece (`2 * H ≤ n_c`) leaves conditional spoiling
probability at any unrevealed position `p ∉ S` at most `2 * F_c / n_c` whenever `#B ≤ F_c`. -/
theorem permFiber_bad_prob_le_two_mul {n_c H F_c : ℕ} {S : Finset (Fin n_c)}
    {f : Fin n_c → Fin n_c} (hfib : (permFiber S f).Nonempty)
    (hS : S.card < H) (hH : 2 * H ≤ n_c) {p : Fin n_c} (hp : p ∉ S)
    {B : Finset (Fin n_c)} (hB : B.card ≤ F_c) :
    (((permFiber S f).filter (fun σ => σ p ∈ B)).card : ℚ) / ((permFiber S f).card : ℚ) ≤
      2 * (F_c : ℚ) / (n_c : ℚ) := by
  rw [permFiber_bad_prob_eq hfib hp B]
  have hsub_le : (B \ S.image f).card ≤ F_c :=
    le_trans (card_le_card sdiff_subset) hB
  have hrem_nn : (0 : ℚ) ≤ ((n_c - S.card : ℕ) : ℚ) := Nat.cast_nonneg _
  have hstep1 :
      ((B \ S.image f).card : ℚ) / ((n_c - S.card : ℕ) : ℚ) ≤
        (F_c : ℚ) / ((n_c - S.card : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsub_le) hrem_nn
  exact le_trans hstep1 (conditional_hazard_le_two_mul hS hH)

/-- **Exact Uniform-Permutation Single-Slot Marginal Identity (`#B / n_c`).**
Across all `n_c!` permutations `σ : Equiv.Perm (Fin n_c)`, for each fixed slot `r : Fin n_c` and
bad target set `B : Finset (Fin n_c)`, the exact fraction of permutations with `σ r ∈ B` is
`#B / n_c`. -/
theorem uniform_perm_slot_bad_prob {n_c : ℕ} (r : Fin n_c) (B : Finset (Fin n_c)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => σ r ∈ B)).card : ℚ) /
      (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) =
      (B.card : ℚ) / (n_c : ℚ) := by
  have hfib_univ : permFiber (∅ : Finset (Fin n_c)) id = Finset.univ := by
    ext σ
    simp [permFiber]
  have hne : (permFiber (∅ : Finset (Fin n_c)) id).Nonempty := by
    rw [hfib_univ]
    exact ⟨Equiv.refl (Fin n_c), mem_univ _⟩
  have hprob := permFiber_bad_prob_eq hne (notMem_empty r) B
  simpa [hfib_univ] using hprob

/-- Cleared factorial integer form of the single-slot uniform permutation marginal:
`n_c * #{σ : Equiv.Perm (Fin n_c) | σ r ∈ B} = #B * n_c!`. -/
theorem uniform_perm_slot_bad_card_mul {n_c : ℕ} (r : Fin n_c) (B : Finset (Fin n_c)) :
    n_c * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => σ r ∈ B)).card =
      B.card * n_c.factorial := by
  have hn_pos : 0 < n_c := Fin.pos r
  have hfact_pos : 0 < Fintype.card (Equiv.Perm (Fin n_c)) := Fintype.card_pos
  have hprob := uniform_perm_slot_bad_prob r B
  have hn_ne : (n_c : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) ≠ 0 := by exact_mod_cast hfact_pos.ne'
  have hq :
      (n_c : ℚ) * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => σ r ∈ B)).card : ℚ) =
        (B.card : ℚ) * (n_c.factorial : ℚ) := by
    have h1 := (div_eq_div_iff hcard_ne hn_ne).mp hprob
    rw [Fintype.card_perm, Fintype.card_fin] at h1
    linarith
  exact_mod_cast hq

lemma sum_div_rat {ι : Type*} (s : Finset ι) (g : ι → ℚ) (d : ℚ) :
    (∑ i ∈ s, g i) / d = ∑ i ∈ s, g i / d := by
  simp only [div_eq_mul_inv, sum_mul]

/-- **Exact Uniform-Permutation `H`-Slot Expected Bad-Hit Identity.**
Over any inspected slot set `slots : Finset (Fin n_c)` and bad subset `B : Finset (Fin n_c)`,
the average number of bad hits `#({r ∈ slots | σ r ∈ B})` across all `σ : Equiv.Perm (Fin n_c)`
equals `#slots * #B / n_c`. -/
theorem uniform_perm_expected_bad_hits {n_c : ℕ} (slots : Finset (Fin n_c))
    (B : Finset (Fin n_c)) :
    (∑ σ : Equiv.Perm (Fin n_c), ((slots.filter (fun r => σ r ∈ B)).card : ℚ)) /
      (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) =
      (slots.card : ℚ) * (B.card : ℚ) / (n_c : ℚ) := by
  have hpoint : ∀ σ : Equiv.Perm (Fin n_c),
      ((slots.filter (fun r => σ r ∈ B)).card : ℚ) =
        ∑ r ∈ slots, (if σ r ∈ B then (1 : ℚ) else 0) := by
    intro σ
    rw [card_filter]
    push_cast
    rfl
  simp_rw [hpoint]
  rw [sum_comm, sum_div_rat]
  have hslot : ∀ r ∈ slots,
      (∑ x : Equiv.Perm (Fin n_c), (if x r ∈ B then (1 : ℚ) else 0)) /
        (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) =
        (B.card : ℚ) / (n_c : ℚ) := by
    intro r _
    have hsum_ind :
        (∑ x : Equiv.Perm (Fin n_c), (if x r ∈ B then (1 : ℚ) else 0)) =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => σ r ∈ B)).card : ℚ) := by
      rw [← sum_filter]
      simp
    rw [hsum_ind]
    exact uniform_perm_slot_bad_prob r B
  rw [sum_congr rfl hslot, sum_const, nsmul_eq_mul, mul_div_assoc]

/-- Specialization of `uniform_perm_expected_bad_hits` when `slots.card = H`. -/
theorem uniform_perm_expected_bad_hits_of_card {n_c H : ℕ} {slots : Finset (Fin n_c)}
    (hslots : slots.card = H) (B : Finset (Fin n_c)) :
    (∑ σ : Equiv.Perm (Fin n_c), ((slots.filter (fun r => σ r ∈ B)).card : ℚ)) /
      (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) =
      (H : ℚ) * (B.card : ℚ) / (n_c : ℚ) := by
  rw [uniform_perm_expected_bad_hits, hslots]

/-- **Uniform-Permutation `H`-Slot Union Spoiling Upper Bound (`≤ #slots * #B / n_c`).**
The fraction of permutations `σ : Equiv.Perm (Fin n_c)` mapping at least one slot `r ∈ slots`
into `B` is at most `#slots * #B / n_c`. -/
theorem uniform_perm_union_bad_prob_le {n_c : ℕ} (slots : Finset (Fin n_c))
    (B : Finset (Fin n_c)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => ∃ r ∈ slots, σ r ∈ B)).card : ℚ) /
      (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) ≤
      (slots.card : ℚ) * (B.card : ℚ) / (n_c : ℚ) := by
  rw [← uniform_perm_expected_bad_hits slots B]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hind :
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => ∃ r ∈ slots, σ r ∈ B)).card : ℚ) =
        ∑ σ : Equiv.Perm (Fin n_c), (if ∃ r ∈ slots, σ r ∈ B then (1 : ℚ) else 0) := by
    rw [← sum_filter]
    simp
  rw [hind]
  refine sum_le_sum fun σ _ => ?_
  split_ifs with hex
  · rcases hex with ⟨r, hr, hrb⟩
    have hpos : 1 ≤ (slots.filter (fun r => σ r ∈ B)).card :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hrb⟩⟩
    exact_mod_cast hpos
  · exact Nat.cast_nonneg _

/-- Specialization of `uniform_perm_union_bad_prob_le` when `slots.card = H`. -/
theorem uniform_perm_union_bad_prob_le_of_card {n_c H : ℕ} {slots : Finset (Fin n_c)}
    (hslots : slots.card = H) (B : Finset (Fin n_c)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n_c) => ∃ r ∈ slots, σ r ∈ B)).card : ℚ) /
      (Fintype.card (Equiv.Perm (Fin n_c)) : ℚ) ≤
      (H : ℚ) * (B.card : ℚ) / (n_c : ℚ) := by
  rw [← hslots]
  exact uniform_perm_union_bad_prob_le slots B

/-! ### Multi-Piece Linearity of Expectation & Markov Union Bound Without Inter-Piece Independence -/

/-- **Multi-Piece Linearity of Expectation (`W1727` §4 Eq. (6)).**
Across any family of piece variables `X : ι → α → ℚ` on a finite sample space `Ω : Finset α`,
the sample average of `∑_{c ∈ C} X c ω` equals the sum of the piece averages, with **no**
inter-piece independence assumption. -/
theorem expectation_sum_pieces {α ι : Type*} (Ω : Finset α) (C : Finset ι)
    (X : ι → α → ℚ) :
    (∑ ω ∈ Ω, ∑ c ∈ C, X c ω) / (Ω.card : ℚ) =
      ∑ c ∈ C, (∑ ω ∈ Ω, X c ω) / (Ω.card : ℚ) := by
  rw [sum_comm, sum_div_rat]

/-- **First-Moment Realization Across Correlated Pieces (`W1727` §4).**
On any nonempty finite sample space `Ω : Finset α`, there exists an outcome `ω ∈ Ω` whose total
cost `∑_{c ∈ C} X c ω` is at most the sum of piece expectations. -/
theorem exists_sample_le_expectation_sum {α ι : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    (C : Finset ι) (X : ι → α → ℚ) :
    ∃ ω ∈ Ω, ∑ c ∈ C, X c ω ≤ ∑ c ∈ C, (∑ ω' ∈ Ω, X c ω') / (Ω.card : ℚ) := by
  rw [← expectation_sum_pieces Ω C X]
  by_contra hnot
  simp only [not_exists, not_and, not_le] at hnot
  have hcard_pos : (0 : ℚ) < (Ω.card : ℚ) := by exact_mod_cast hΩ.card_pos
  have hsum_gt :
      ∑ _ω ∈ Ω, ((∑ ω' ∈ Ω, ∑ c ∈ C, X c ω') / (Ω.card : ℚ)) <
        ∑ ω ∈ Ω, ∑ c ∈ C, X c ω :=
    sum_lt_sum_of_nonempty hΩ hnot
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'] at hsum_gt
  exact lt_irrefl _ hsum_gt

/-- **Multi-Piece Indicator / Markov Union Bound Without Inter-Piece Independence (`W1727` §4).**
For any family of piece failure predicates `bad : ι → α → Prop` on `Ω : Finset α`, the fraction of
outcomes failing on at least one piece `c ∈ C` is at most the sum of individual piece failure
fractions. -/
theorem indicator_union_bound_pieces {α ι : Type*} (Ω : Finset α) (C : Finset ι)
    (bad : ι → α → Prop) :
    open Classical in
    ((Ω.filter (fun ω => ∃ c ∈ C, bad c ω)).card : ℚ) / (Ω.card : ℚ) ≤
      ∑ c ∈ C, ((Ω.filter (bad c)).card : ℚ) / (Ω.card : ℚ) := by
  classical
  rw [← sum_div_rat]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hbi :
      Ω.filter (fun ω => ∃ c ∈ C, bad c ω) = C.biUnion (fun c => Ω.filter (bad c)) := by
    ext ω
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hω, c, hc, hbad⟩ => ⟨c, hc, hω, hbad⟩,
      fun ⟨c, hc, hω, hbad⟩ => ⟨hω, c, hc, hbad⟩⟩
  rw [hbi]
  exact_mod_cast card_biUnion_le

/-! ## §3. In-Kernel Certificate (`decide +kernel`) of the `W1727` §7 Level-18 5-Column Witness -/

/-- **Exact Rational Exponent Audit for `W1727` §§2–4, §6 (`e = 1 / 256`).** -/
theorem w1727_exponent_inequalities :
    let e : ℚ := 1 / 256
    10 * e + 3 / 10 = 3390625 / 10000000 ∧
    (14 : ℚ) / 10 - (13 / 10 + 1 / 16) > 18 / 1000 ∧
    (42 : ℚ) / 100 - (3390625 / 10000000 + 1 / 16) > 18 / 1000 ∧
    (16 : ℚ) / 1000 - 3 * e / 2 > 1 / 100 ∧
    (5395 : ℚ) / 10000 + 1 / 2 - e / 2 = 1037546875 / 1000000000 ∧
    (1037546875 : ℚ) / 1000000000 > 1037 / 1000 := by
  norm_num

/-- Linear-time shortcut orbit evaluator returning `(T₁^[t] z, Cycles.oddCount z t)`. -/
def traceT₁ : ℕ → ℕ → ℕ × ℕ
  | 0, z => (z, 0)
  | t + 1, z =>
      let res := traceT₁ t (T₁ z)
      (res.1, z % 2 + res.2)

/-- Exact semantic equivalence of `traceT₁` with `(T₁^[t] z, Cycles.oddCount z t)`. -/
theorem traceT₁_eq (t z : ℕ) :
    traceT₁ t z = (T₁^[t] z, Cycles.oddCount z t) := by
  induction t generalizing z with
  | zero =>
      simp [traceT₁, Affine.oddCount_zero]
  | succ t ih =>
      simp only [traceT₁, ih (T₁ z), Function.iterate_succ_apply, Affine.oddCount_succ_left]

/-- Linear-time first-entry search into `{v | v ≤ cap}` tracking `(date, oddCount, site)`. -/
def firstEntryAux (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, z, t, k => if z ≤ cap then some (t, k, z) else none
  | fuel + 1, z, t, k =>
      if z ≤ cap then some (t, k, z)
      else firstEntryAux cap fuel (T₁ z) (t + 1) (k + z % 2)

/-- First entry `(t, k, a)` of `z` into `{v | v ≤ cap}` within `fuel` steps of `T₁`. -/
def firstEntry (fuel cap z : ℕ) : Option (ℕ × ℕ × ℕ) :=
  firstEntryAux cap fuel z 0 0

lemma firstEntryAux_spec (cap : ℕ) :
    ∀ (fuel z₀ z t k t' k' a : ℕ),
      z = T₁^[t] z₀ →
      k = Cycles.oddCount z₀ t →
      (∀ s < t, cap < T₁^[s] z₀) →
      firstEntryAux cap fuel z t k = some (t', k', a) →
      T₁^[t'] z₀ = a ∧ Cycles.oddCount z₀ t' = k' ∧ a ≤ cap ∧ ∀ s < t', cap < T₁^[s] z₀
  | 0, z₀, z, t, k, t', k', a, hz, hk, hprev, heq => by
      simp only [firstEntryAux] at heq
      split_ifs at heq with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hz.symm, hk.symm, hle, hprev⟩
  | fuel + 1, z₀, z, t, k, t', k', a, hz, hk, hprev, heq => by
      simp only [firstEntryAux] at heq
      split_ifs at heq with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨hz.symm, hk.symm, hle, hprev⟩
      · have hz_next : T₁ z = T₁^[t + 1] z₀ := by
          rw [Function.iterate_succ_apply', ← hz]
        have hk_next : k + z % 2 = Cycles.oddCount z₀ (t + 1) := by
          rw [Cycles.oddCount_succ, ← hk, ← hz]
        have hprev_next : ∀ s < t + 1, cap < T₁^[s] z₀ := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hprev s hlt
          · rw [← hz]
            omega
        exact firstEntryAux_spec cap fuel z₀ (T₁ z) (t + 1) (k + z % 2) t' k' a
          hz_next hk_next hprev_next heq

/-- **Exact Semantic Soundness of `firstEntry`.**
Whenever `firstEntry fuel cap z = some (t, k, a)`, `t` is the exact first hitting time of
`{v | v ≤ cap}` under `T₁`, `k = Cycles.oddCount z t`, and `a = T₁^[t] z ≤ cap`. -/
theorem firstEntry_spec {fuel cap z t k a : ℕ}
    (h : firstEntry fuel cap z = some (t, k, a)) :
    T₁^[t] z = a ∧ Cycles.oddCount z t = k ∧ a ≤ cap ∧ ∀ s < t, cap < T₁^[s] z :=
  firstEntryAux_spec cap fuel z z 0 0 t k a rfl (Affine.oddCount_zero z).symm
    (fun _ hs => absurd hs (Nat.not_lt_zero _)) h

/-- Linear-time prefix collector returning all visited states `[z, T₁ z, …, T₁^[t] z]` through the
first entry of `z` into `{v | v ≤ cap}`. -/
def prefixThroughCap : ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, cap, z => if z ≤ cap then some [z] else none
  | fuel + 1, cap, z =>
      if z ≤ cap then some [z]
      else
        match prefixThroughCap fuel cap (T₁ z) with
        | none => none
        | some rest => some (z :: rest)

/-- **Exact Semantic Soundness of `prefixThroughCap`.**
Whenever `prefixThroughCap fuel cap z = some L`, `z` enters `{v | v ≤ cap}` at a unique first time
`t ≤ fuel`, and every trajectory state `T₁^[s] z` for `s ≤ t` belongs to `L`. -/
theorem prefixThroughCap_spec :
    ∀ {fuel cap z : ℕ} {L : List ℕ},
      prefixThroughCap fuel cap z = some L →
      ∃ t ≤ fuel, T₁^[t] z ≤ cap ∧ (∀ s < t, cap < T₁^[s] z) ∧ ∀ s ≤ t, T₁^[s] z ∈ L
  | 0, cap, z, L, h => by
      simp only [prefixThroughCap] at h
      split_ifs at h with hle
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨0, le_refl 0, hle, fun _ hs => absurd hs (Nat.not_lt_zero _), ?_⟩
      intro s hs
      have hs0 : s = 0 := by omega
      subst hs0
      simp
  | fuel + 1, cap, z, L, h => by
      simp only [prefixThroughCap] at h
      split_ifs at h with hle
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨0, Nat.zero_le _, hle, fun _ hs => absurd hs (Nat.not_lt_zero _), ?_⟩
        intro s hs
        have hs0 : s = 0 := by omega
        subst hs0
        simp
      · cases hrest : prefixThroughCap fuel cap (T₁ z) with
        | none =>
            rw [hrest] at h
            cases h
        | some rest =>
            rw [hrest, Option.some.injEq] at h
            subst h
            obtain ⟨t, ht_le, ht_cap, ht_prev, ht_mem⟩ := prefixThroughCap_spec hrest
            refine ⟨t + 1, Nat.succ_le_succ ht_le, ?_, ?_, ?_⟩
            · simpa [Function.iterate_succ_apply] using ht_cap
            · intro s hs
              cases s with
              | zero =>
                  simpa using Nat.lt_of_not_ge hle
              | succ s =>
                  simpa [Function.iterate_succ_apply] using ht_prev s (Nat.lt_of_succ_lt_succ hs)
            · intro s hs
              cases s with
              | zero =>
                  simp
              | succ s =>
                  rw [Function.iterate_succ_apply]
                  exact List.mem_cons_of_mem z (ht_mem s (Nat.le_of_succ_le_succ hs))

/-- First 5-column level-18 parent list of `W1727` §7. -/
def witnessRow1 : List ℕ := [282837, 313894, 348371, 386636, 429095]

/-- Second 5-column level-18 parent list of `W1727` §7. -/
def witnessRow2 : List ℕ := [280582, 311370, 345568, 383258, 425363]

/-- First 5-column list after exchanging interior columns `1..3` as a single 3-row stretch. -/
def exchangedRow1 : List ℕ := [282837, 311370, 345568, 383258, 429095]

/-- Second 5-column list after exchanging interior columns `1..3` as a single 3-row stretch. -/
def exchangedRow2 : List ℕ := [280582, 313894, 348371, 386636, 425363]

/-- Six starting arms (`2n` and `2n + 1`) of the 3-column interior stretch of `witnessRow1`. -/
def stretch1Arms : List ℕ :=
  [313894, 348371, 386636].flatMap (fun n => [2 * n, 2 * n + 1])

/-- Six starting arms (`2n` and `2n + 1`) of the 3-column interior stretch of `witnessRow2`. -/
def stretch2Arms : List ℕ :=
  [311370, 345568, 383258].flatMap (fun n => [2 * n, 2 * n + 1])

/-- Computable early-link test (`S = 6`, `S + p = 22`, `r = 10`) between adjacent parents `n₀, n₁`. -/
def checkEarlyLink (n₀ n₁ : ℕ) : Bool :=
  let (vx, kx) := traceT₁ 6 (2 * n₀)
  let (vy, ky) := traceT₁ 22 (2 * n₁ + 1)
  decide (vx = vy ∧ ky = kx + 10)

/-- Computable altered-boundary test: early equality at `(6, 22)` fails, while first landings in
`[1, 12]` share the same site and retain exact clock shifts `(p, r) = (16, 10)`. -/
def checkBoundaryLink (n₀ n₁ : ℕ) : Bool :=
  let (vx, _) := traceT₁ 6 (2 * n₀)
  let (vy, _) := traceT₁ 22 (2 * n₁ + 1)
  match firstEntry 160 12 (2 * n₀), firstEntry 160 12 (2 * n₁ + 1) with
  | some (tx, kx, ax), some (ty, ky, ay) =>
      decide (vx ≠ vy ∧ ax = ay ∧ ty = tx + 16 ∧ ky = kx + 10)
  | _, _ => false

/-- Computable deadline-`90` exit test: even start `2n` enters `[1, 2]` strictly after `90`, while
odd start `2n + 1` enters `[1, 2]` at or before `90`. -/
def checkExit90 (n : ℕ) : Bool :=
  match firstEntry 160 2 (2 * n), firstEntry 160 2 (2 * n + 1) with
  | some (tx, _, _), some (ty, _, _) => decide (90 < tx ∧ ty ≤ 90)
  | _, _ => false

/-- Computable prefix-disjointness test through `cap` between two arms `a₁` and `a₂`. -/
def checkArmsDisjointThrough (fuel cap a₁ a₂ : ℕ) : Bool :=
  match prefixThroughCap fuel cap a₁, prefixThroughCap fuel cap a₂ with
  | some L₁, some L₂ => L₁.all (fun u => !(L₂.contains u))
  | _, _ => false

/-- Complete computable boolean certificate for the `W1727` §7 level-18 5-column stretch-exchange
witness (`S = 6, p = 16, r = 10, w = 90, U = 12, R = 1024`). -/
def w1727Level18WitnessCheck : Bool :=
  let inLevel18 := fun (row : List ℕ) =>
    row.all (fun n => decide (262144 ≤ n ∧ n < 524288))
  let origOk := fun (row : List ℕ) =>
    match row with
    | [n0, n1, n2, n3, n4] =>
        inLevel18 row &&
        decide (n0 < n1 ∧ n1 < n2 ∧ n2 < n3 ∧ n3 < n4) &&
        checkExit90 n2 &&
        decide (firstEntry 160 12 (2 * n1 + 1) = some (65, 31, 11)) &&
        decide (firstEntry 160 12 (2 * n3) = some (121, 66, 10)) &&
        checkEarlyLink n0 n1 && checkEarlyLink n1 n2 &&
        checkEarlyLink n2 n3 && checkEarlyLink n3 n4
    | _ => false
  let exchOk := fun (ex : List ℕ) =>
    match ex with
    | [e0, e1, e2, e3, e4] =>
        inLevel18 ex &&
        decide (e0 < e1 ∧ e1 < e2 ∧ e2 < e3 ∧ e3 < e4) &&
        checkBoundaryLink e0 e1 &&
        checkEarlyLink e1 e2 &&
        checkEarlyLink e2 e3 &&
        checkBoundaryLink e3 e4
    | _ => false
  let allReachOne :=
    (witnessRow1 ++ witnessRow2).all (fun n =>
      (firstEntry 160 1 (2 * n)).isSome && (firstEntry 160 1 (2 * n + 1)).isSome)
  let prefixesDisjoint :=
    stretch1Arms.all (fun a₁ =>
      stretch2Arms.all (fun a₂ => checkArmsDisjointThrough 120 1024 a₁ a₂))
  origOk witnessRow1 && origOk witnessRow2 &&
  exchOk exchangedRow1 && exchOk exchangedRow2 &&
  allReachOne && prefixesDisjoint

/-- **In-Kernel Certificate (`decide +kernel`) of the `W1727` §7 Level-18 5-Column Witness.** -/
theorem w1727Level18WitnessCheck_true : w1727Level18WitnessCheck = true := by
  decide +kernel

/-- **Level-18 Bounds, Strict Path Order, and Exact Inventory Preservation (`List.Perm`).** -/
theorem w1727_witness_level18_sorted_and_perm :
    (∀ n ∈ witnessRow1, 2 ^ 18 ≤ n ∧ n < 2 ^ 19) ∧
    (∀ n ∈ witnessRow2, 2 ^ 18 ≤ n ∧ n < 2 ^ 19) ∧
    witnessRow1.Pairwise (· < ·) ∧
    witnessRow2.Pairwise (· < ·) ∧
    exchangedRow1.Pairwise (· < ·) ∧
    exchangedRow2.Pairwise (· < ·) ∧
    (exchangedRow1 ++ exchangedRow2).Perm (witnessRow1 ++ witnessRow2) := by
  decide +kernel

/-- **Semantic Early-Link Theorem on `T₁` and `Cycles.oddCount` (`S = 6, S + p = 22, r = 10`).** -/
lemma earlyLink_spec {n₀ n₁ : ℕ} (h : checkEarlyLink n₀ n₁ = true) :
    T₁^[6] (2 * n₀) = T₁^[22] (2 * n₁ + 1) ∧
    Cycles.oddCount (2 * n₁ + 1) 22 = Cycles.oddCount (2 * n₀) 6 + 10 := by
  unfold checkEarlyLink at h
  rw [traceT₁_eq 6 (2 * n₀), traceT₁_eq 22 (2 * n₁ + 1)] at h
  simpa using of_decide_eq_true h

/-- **Semantic Altered-Boundary Link Theorem on `T₁`, `Cycles.oddCount`, and `[1, 12]` Landings.** -/
lemma boundaryLink_spec {n₀ n₁ : ℕ} (h : checkBoundaryLink n₀ n₁ = true) :
    T₁^[6] (2 * n₀) ≠ T₁^[22] (2 * n₁ + 1) ∧
    ∃ tx ty a : ℕ,
      T₁^[tx] (2 * n₀) = a ∧ T₁^[ty] (2 * n₁ + 1) = a ∧ a ≤ 12 ∧
      (∀ s < tx, 12 < T₁^[s] (2 * n₀)) ∧
      (∀ s < ty, 12 < T₁^[s] (2 * n₁ + 1)) ∧
      ty = tx + 16 ∧
      Cycles.oddCount (2 * n₁ + 1) ty = Cycles.oddCount (2 * n₀) tx + 10 := by
  unfold checkBoundaryLink at h
  rw [traceT₁_eq 6 (2 * n₀), traceT₁_eq 22 (2 * n₁ + 1)] at h
  cases hx : firstEntry 160 12 (2 * n₀) with
  | none =>
      rw [hx] at h
      cases h
  | some px =>
      rcases px with ⟨tx, kx, ax⟩
      cases hy : firstEntry 160 12 (2 * n₁ + 1) with
      | none =>
          rw [hx, hy] at h
          cases h
      | some py =>
          rcases py with ⟨ty, ky, ay⟩
          rw [hx, hy] at h
          rcases of_decide_eq_true h with ⟨hne, hax, hty, hky⟩
          obtain ⟨hTx, hkx, hax12, hprevx⟩ := firstEntry_spec hx
          obtain ⟨hTy, hky_eq, _, hprevy⟩ := firstEntry_spec hy
          subst hax
          refine ⟨hne, tx, ty, ax, hTx, hTy, hax12, hprevx, hprevy, hty, ?_⟩
          omega

/-- **Semantic `W1727` §7 Witness Theorem: Centers Are Exits, Exposed Landings Match at `U = 12`,
and Exchanged Rows Keep Interior Early Links + Exact `(16, 10)` Boundary Landing Shifts.** -/
theorem w1727_witness_links_exits_and_landings :
    -- Both center rows (348371 and 345568) are deadline-90 exits:
    ((∀ s ≤ 90, 2 < T₁^[s] (2 * 348371)) ∧ T₁^[90] (2 * 348371 + 1) ≤ 2) ∧
    ((∀ s ≤ 90, 2 < T₁^[s] (2 * 345568)) ∧ T₁^[90] (2 * 345568 + 1) ≤ 2) ∧
    -- Exposed left odd arms (313894, 311370) both first land in [1, 12] at (65, 31, 11):
    (T₁^[65] (2 * 313894 + 1) = 11 ∧ Cycles.oddCount (2 * 313894 + 1) 65 = 31 ∧
      ∀ s < 65, 12 < T₁^[s] (2 * 313894 + 1)) ∧
    (T₁^[65] (2 * 311370 + 1) = 11 ∧ Cycles.oddCount (2 * 311370 + 1) 65 = 31 ∧
      ∀ s < 65, 12 < T₁^[s] (2 * 311370 + 1)) ∧
    -- Exposed right even arms (386636, 383258) both first land in [1, 12] at (121, 66, 10):
    (T₁^[121] (2 * 386636) = 10 ∧ Cycles.oddCount (2 * 386636) 121 = 66 ∧
      ∀ s < 121, 12 < T₁^[s] (2 * 386636)) ∧
    (T₁^[121] (2 * 383258) = 10 ∧ Cycles.oddCount (2 * 383258) 121 = 66 ∧
      ∀ s < 121, 12 < T₁^[s] (2 * 383258)) ∧
    -- Exchanged rows keep interior early links (columns 1->2 and 2->3):
    (T₁^[6] (2 * 311370) = T₁^[22] (2 * 345568 + 1) ∧
      Cycles.oddCount (2 * 345568 + 1) 22 = Cycles.oddCount (2 * 311370) 6 + 10) ∧
    (T₁^[6] (2 * 345568) = T₁^[22] (2 * 383258 + 1) ∧
      Cycles.oddCount (2 * 383258 + 1) 22 = Cycles.oddCount (2 * 345568) 6 + 10) ∧
    (T₁^[6] (2 * 313894) = T₁^[22] (2 * 348371 + 1) ∧
      Cycles.oddCount (2 * 348371 + 1) 22 = Cycles.oddCount (2 * 313894) 6 + 10) ∧
    (T₁^[6] (2 * 348371) = T₁^[22] (2 * 386636 + 1) ∧
      Cycles.oddCount (2 * 386636 + 1) 22 = Cycles.oddCount (2 * 348371) 6 + 10) ∧
    -- All four altered boundary links break early (6, 22) equality but retain (16, 10) landing shifts at U = 12:
    (T₁^[6] (2 * 282837) ≠ T₁^[22] (2 * 311370 + 1) ∧
      ∃ tx ty a, T₁^[tx] (2 * 282837) = a ∧ T₁^[ty] (2 * 311370 + 1) = a ∧ a ≤ 12 ∧
        (∀ s < tx, 12 < T₁^[s] (2 * 282837)) ∧ (∀ s < ty, 12 < T₁^[s] (2 * 311370 + 1)) ∧
        ty = tx + 16 ∧ Cycles.oddCount (2 * 311370 + 1) ty = Cycles.oddCount (2 * 282837) tx + 10) ∧
    (T₁^[6] (2 * 383258) ≠ T₁^[22] (2 * 429095 + 1) ∧
      ∃ tx ty a, T₁^[tx] (2 * 383258) = a ∧ T₁^[ty] (2 * 429095 + 1) = a ∧ a ≤ 12 ∧
        (∀ s < tx, 12 < T₁^[s] (2 * 383258)) ∧ (∀ s < ty, 12 < T₁^[s] (2 * 429095 + 1)) ∧
        ty = tx + 16 ∧ Cycles.oddCount (2 * 429095 + 1) ty = Cycles.oddCount (2 * 383258) tx + 10) ∧
    (T₁^[6] (2 * 280582) ≠ T₁^[22] (2 * 313894 + 1) ∧
      ∃ tx ty a, T₁^[tx] (2 * 280582) = a ∧ T₁^[ty] (2 * 313894 + 1) = a ∧ a ≤ 12 ∧
        (∀ s < tx, 12 < T₁^[s] (2 * 280582)) ∧ (∀ s < ty, 12 < T₁^[s] (2 * 313894 + 1)) ∧
        ty = tx + 16 ∧ Cycles.oddCount (2 * 313894 + 1) ty = Cycles.oddCount (2 * 280582) tx + 10) ∧
    (T₁^[6] (2 * 386636) ≠ T₁^[22] (2 * 425363 + 1) ∧
      ∃ tx ty a, T₁^[tx] (2 * 386636) = a ∧ T₁^[ty] (2 * 425363 + 1) = a ∧ a ≤ 12 ∧
        (∀ s < tx, 12 < T₁^[s] (2 * 386636)) ∧ (∀ s < ty, 12 < T₁^[s] (2 * 425363 + 1)) ∧
        ty = tx + 16 ∧ Cycles.oddCount (2 * 425363 + 1) ty = Cycles.oddCount (2 * 386636) tx + 10) := by
  have hc1e : firstEntry 160 2 (2 * 348371) = some (128, 69, 2) := by decide +kernel
  have hc1o : firstEntry 160 2 (2 * 348371 + 1) = some (90, 45, 2) := by decide +kernel
  have hc2e : firstEntry 160 2 (2 * 345568) = some (109, 57, 2) := by decide +kernel
  have hc2o : firstEntry 160 2 (2 * 345568 + 1) = some (90, 45, 2) := by decide +kernel
  have hl1 : firstEntry 160 12 (2 * 313894 + 1) = some (65, 31, 11) := by decide +kernel
  have hl2 : firstEntry 160 12 (2 * 311370 + 1) = some (65, 31, 11) := by decide +kernel
  have hr1 : firstEntry 160 12 (2 * 386636) = some (121, 66, 10) := by decide +kernel
  have hr2 : firstEntry 160 12 (2 * 383258) = some (121, 66, 10) := by decide +kernel
  have hi1 : checkEarlyLink 311370 345568 = true := by decide +kernel
  have hi2 : checkEarlyLink 345568 383258 = true := by decide +kernel
  have hi3 : checkEarlyLink 313894 348371 = true := by decide +kernel
  have hi4 : checkEarlyLink 348371 386636 = true := by decide +kernel
  have hb1 : checkBoundaryLink 282837 311370 = true := by decide +kernel
  have hb2 : checkBoundaryLink 383258 429095 = true := by decide +kernel
  have hb3 : checkBoundaryLink 280582 313894 = true := by decide +kernel
  have hb4 : checkBoundaryLink 386636 425363 = true := by decide +kernel
  obtain ⟨_, _, _, hp1e⟩ := firstEntry_spec hc1e
  obtain ⟨hT1o, _, _, _⟩ := firstEntry_spec hc1o
  obtain ⟨_, _, _, hp2e⟩ := firstEntry_spec hc2e
  obtain ⟨hT2o, _, _, _⟩ := firstEntry_spec hc2o
  obtain ⟨hTl1, hkl1, _, hpl1⟩ := firstEntry_spec hl1
  obtain ⟨hTl2, hkl2, _, hpl2⟩ := firstEntry_spec hl2
  obtain ⟨hTr1, hkr1, _, hpr1⟩ := firstEntry_spec hr1
  obtain ⟨hTr2, hkr2, _, hpr2⟩ := firstEntry_spec hr2
  refine ⟨⟨fun s hs => hp1e s (by omega), by omega⟩,
    ⟨fun s hs => hp2e s (by omega), by omega⟩,
    ⟨hTl1, hkl1, hpl1⟩, ⟨hTl2, hkl2, hpl2⟩,
    ⟨hTr1, hkr1, hpr1⟩, ⟨hTr2, hkr2, hpr2⟩,
    earlyLink_spec hi1, earlyLink_spec hi2, earlyLink_spec hi3, earlyLink_spec hi4,
    boundaryLink_spec hb1, boundaryLink_spec hb2, boundaryLink_spec hb3, boundaryLink_spec hb4⟩

/-- **Semantic Pairwise Trajectory-Prefix Disjointness Through `R = 1024` Across the Exchanged
Stretches (`W1727` §1 Claim 1–2 & §7).**
Every arm `a₁ ∈ stretch1Arms` and `a₂ ∈ stretch2Arms` enters `[1, 1024]` at first-entry times
`t₁, t₂ ≤ 120`, and their entire trajectory prefixes through first entry (including unequal dates)
are completely disjoint (`T₁^[s₁] a₁ ≠ T₁^[s₂] a₂` for all `s₁ ≤ t₁`, `s₂ ≤ t₂`). -/
theorem w1727_witness_stretches_disjoint_through_1024 :
    ∀ a₁ ∈ stretch1Arms, ∀ a₂ ∈ stretch2Arms,
      ∃ t₁ ≤ 120, ∃ t₂ ≤ 120,
        T₁^[t₁] a₁ ≤ 1024 ∧ (∀ s < t₁, 1024 < T₁^[s] a₁) ∧
        T₁^[t₂] a₂ ≤ 1024 ∧ (∀ s < t₂, 1024 < T₁^[s] a₂) ∧
        ∀ s₁ ≤ t₁, ∀ s₂ ≤ t₂, T₁^[s₁] a₁ ≠ T₁^[s₂] a₂ := by
  have hcert :
      (stretch1Arms.all fun a₁ =>
        stretch2Arms.all fun a₂ => checkArmsDisjointThrough 120 1024 a₁ a₂) = true := by
    decide +kernel
  intro a₁ ha₁ a₂ ha₂
  have h1 := List.all_eq_true.mp hcert a₁ ha₁
  have hpair := List.all_eq_true.mp h1 a₂ ha₂
  unfold checkArmsDisjointThrough at hpair
  cases hL₁ : prefixThroughCap 120 1024 a₁ with
  | none =>
      rw [hL₁] at hpair
      cases hpair
  | some L₁ =>
      cases hL₂ : prefixThroughCap 120 1024 a₂ with
      | none =>
          rw [hL₁, hL₂] at hpair
          cases hpair
      | some L₂ =>
          rw [hL₁, hL₂] at hpair
          obtain ⟨t₁, ht₁_le, ht₁_cap, ht₁_prev, ht₁_mem⟩ := prefixThroughCap_spec hL₁
          obtain ⟨t₂, ht₂_le, ht₂_cap, ht₂_prev, ht₂_mem⟩ := prefixThroughCap_spec hL₂
          refine ⟨t₁, ht₁_le, t₂, ht₂_le, ht₁_cap, ht₁_prev, ht₂_cap, ht₂_prev, ?_⟩
          intro s₁ hs₁ s₂ hs₂ heq
          have hm₁ : T₁^[s₁] a₁ ∈ L₁ := ht₁_mem s₁ hs₁
          have hm₂ : T₁^[s₁] a₁ ∈ L₂ := heq ▸ ht₂_mem s₂ hs₂
          have hnot := List.all_eq_true.mp hpair (T₁^[s₁] a₁) hm₁
          have hcont : L₂.contains (T₁^[s₁] a₁) = true := List.elem_eq_true_of_mem hm₂
          rw [hcont] at hnot
          cases hnot

/-- **All 20 Starting Arms Across All 10 Witness Parents Reach `1` (`W1727` §7).** -/
theorem w1727_witness_all_arms_reach_one :
    ∀ n ∈ witnessRow1 ++ witnessRow2,
      (∃ t ≤ 160, T₁^[t] (2 * n) = 1) ∧ (∃ t ≤ 160, T₁^[t] (2 * n + 1) = 1) := by
  have hcert :
      ((witnessRow1 ++ witnessRow2).all fun n =>
        (prefixThroughCap 160 1 (2 * n)).isSome &&
        (prefixThroughCap 160 1 (2 * n + 1)).isSome) = true := by
    decide +kernel
  have hpos_iter : ∀ (t x : ℕ), 1 ≤ x → 1 ≤ T₁^[t] x := by
    intro t
    induction t with
    | zero => intro x hx; exact hx
    | succ t ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        have hTx : 1 ≤ T₁ x := by
          unfold T₁
          split_ifs <;> omega
        exact ih (T₁ x) hTx
  have hpos_parent : ∀ n ∈ witnessRow1 ++ witnessRow2, 1 ≤ n := by
    decide +kernel
  intro n hn
  have hboth := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcert n hn)
  have hn1 : 1 ≤ n := hpos_parent n hn
  obtain ⟨L_ev, hL_ev⟩ := Option.isSome_iff_exists.mp hboth.1
  obtain ⟨L_od, hL_od⟩ := Option.isSome_iff_exists.mp hboth.2
  obtain ⟨t_ev, htev_le, htev_cap, _, _⟩ := prefixThroughCap_spec hL_ev
  obtain ⟨t_od, htod_le, htod_cap, _, _⟩ := prefixThroughCap_spec hL_od
  have hge_ev : 1 ≤ T₁^[t_ev] (2 * n) := hpos_iter t_ev (2 * n) (by omega)
  have hge_od : 1 ≤ T₁^[t_od] (2 * n + 1) := hpos_iter t_od (2 * n + 1) (by omega)
  exact ⟨⟨t_ev, htev_le, by omega⟩, ⟨t_od, htod_le, by omega⟩⟩

end PermutationStretches
end Collatz
