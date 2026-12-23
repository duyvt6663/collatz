import Collatz.MCycles.Capacity

/-!
# Rank-cut arc-splitting lemma and valley reciprocal upper bound

Proves that cutting a cycle of `t ≤ M` legs at `j` distinct valleys `< 2^H`
splits `K` into `j` positive arcs `r_1, ..., r_j` (`∑ r_s = t ≤ M`), at most
one of which exceeds `M / 2` and none of which exceeds `M - j + 1`, so
`K ≤ F_H(M - j + 1) + (j - 1) * F_H(M / 2)`. Contrapositively, whenever
`F_H(M - j + 1) + (j - 1) * F_H(M / 2) < a ≤ K`, the `j`-th smallest valley is
at least `2^H`, bounding `∑ i : Fin t, 1 / (v_i : ℝ)` by the computable rational
sum `rankUpperQ`.
-/

namespace Collatz
namespace MCycles

open Finset

set_option exponentiation.threshold 500

/-- **Rank-cut arc-splitting bound**: if at least `j ≥ 1` distinct cycle valleys
are below `2^H`, then `K ≤ F (M - j + 1) + (j - 1) * F (M / 2)`. -/
theorem arc_split_bound {t x M H j : ℕ} (cv : CycleValleys t x)
    (htM : t ≤ M) (hj1 : 1 ≤ j)
    {F : ℕ → ℕ} (hF_mono : ∀ a b, a ≤ b → b ≤ M → F a ≤ F b)
    (hF_arc : ∀ (i : Fin t) (r : ℕ), cv.v i < 2 ^ H → r ≤ M →
      ∑ u ∈ range r, cv.k (cv.shift i u) ≤ F r)
    (hcard : j ≤ (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H)).card) :
    cv.K ≤ F (M - j + 1) + (j - 1) * F (M / 2) := by
  classical
  let S := Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H)
  change j ≤ S.card at hcard
  have hS_le_t : S.card ≤ t := by
    simpa using Finset.card_le_univ S
  have hjt : j ≤ t := le_trans hcard hS_le_t
  obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin j ↪o Fin t := J.orderEmbOfFin hJcard
  have he_lt : ∀ s : Fin j, cv.v (e s) < 2 ^ H := by
    intro s
    have hmem : e s ∈ S := hJS (Finset.orderEmbOfFin_mem J hJcard s)
    exact (Finset.mem_filter.mp hmem).2
  let e0 : Fin t := e ⟨0, hj1⟩
  let a : Fin j → ℕ := fun s => (e s).1 - e0.1
  have ha0 : a ⟨0, hj1⟩ = 0 := Nat.sub_self _
  have he0_le : ∀ s : Fin j, e0.1 ≤ (e s).1 := fun s => e.monotone (Nat.zero_le s.1)
  have ha_lt_t : ∀ s : Fin j, a s < t := fun s => by
    have := (e s).2; dsimp [a]; omega
  have ha_strict : ∀ {s₁ s₂ : Fin j}, s₁ < s₂ → a s₁ < a s₂ := by
    intro s₁ s₂ hlt
    have he_lt' : (e s₁).1 < (e s₂).1 := e.strictMono hlt
    have hle1 := he0_le s₁
    dsimp [a]; omega
  have hshift_a : ∀ (s : Fin j) (u : ℕ),
      cv.shift e0 (a s + u) = cv.shift (e s) u := by
    intro s u
    ext
    simp only [CycleValleys.shift]
    have hle := he0_le s
    have hadd : e0.1 + (a s + u) = (e s).1 + u := by dsimp [a]; omega
    rw [hadd]
  let endPos : Fin j → ℕ := fun s => if hs : s.1 + 1 < j then a ⟨s.1 + 1, hs⟩ else t
  let r : Fin j → ℕ := fun s => endPos s - a s
  have hr_pos : ∀ s : Fin j, 1 ≤ r s := by
    intro s
    dsimp [r, endPos]
    split_ifs with hs
    · have := ha_strict (show s < ⟨s.1 + 1, hs⟩ from Nat.lt_succ_self s.1)
      omega
    · have := ha_lt_t s
      omega
  have hr_add : ∀ s : Fin j, a s + r s = endPos s := by
    intro s; have := hr_pos s; dsimp [r] at this ⊢; omega
  have hpart : ∀ n ≤ j, 1 ≤ n →
      (∑ u ∈ range n, if hu : u < j then r ⟨u, hu⟩ else 0) =
        (if hn : n < j then a ⟨n, hn⟩ else t) ∧
      (∑ u ∈ range n, if hu : u < j then
          ∑ w ∈ range (r ⟨u, hu⟩), cv.k (cv.shift (e ⟨u, hu⟩) w) else 0) =
        ∑ v ∈ range (if hn : n < j then a ⟨n, hn⟩ else t), cv.k (cv.shift e0 v) := by
    intro n hnj hn1
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp only [zero_add, range_one, sum_singleton]
        rw [dif_pos (show 0 < j from hj1), dif_pos (show 0 < j from hj1)]
        have hr0 : r ⟨0, hj1⟩ = if h1 : 1 < j then a ⟨1, h1⟩ else t := by
          have := hr_add ⟨0, hj1⟩
          rw [ha0, zero_add] at this
          exact this
        refine ⟨hr0, ?_⟩
        rw [← hr0]
      · obtain ⟨ih_r, ih_k⟩ := ih (by omega) hnpos
        have hnj' : n < j := by omega
        rw [dif_pos hnj'] at ih_r ih_k
        have hend_n : endPos ⟨n, hnj'⟩ = if hn1' : n + 1 < j then a ⟨n + 1, hn1'⟩ else t := rfl
        constructor
        · rw [Finset.sum_range_succ, ih_r, dif_pos hnj', hr_add ⟨n, hnj'⟩, hend_n]
        · rw [Finset.sum_range_succ, ih_k, dif_pos hnj', ← hend_n, ← hr_add ⟨n, hnj'⟩,
            Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl fun w _ => by rw [hshift_a ⟨n, hnj'⟩ w]
  obtain ⟨hr_sum_range, hk_sum_range⟩ := hpart j le_rfl hj1
  rw [dif_neg (lt_irrefl j)] at hr_sum_range hk_sum_range
  have hr_sum : ∑ s : Fin j, r s = t := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => if hu : u < j then r ⟨u, hu⟩ else 0) j] at hr_sum_range
    rw [← hr_sum_range]
    exact Finset.sum_congr rfl fun s _ => by rw [dif_pos s.2]
  have hK_eq_shift : cv.K = ∑ v ∈ range t, cv.k (cv.shift e0 v) := by
    unfold CycleValleys.K
    rw [← Fin.sum_univ_eq_sum_range (fun v => cv.k (cv.shift e0 v)) t]
    refine (Fintype.sum_bijective (fun i : Fin t => cv.shift e0 i.1) ?_
      (fun i : Fin t => cv.k (cv.shift e0 i.1)) cv.k (fun _ => rfl)).symm
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i₁ i₂ heq
    have hmod : (e0.1 + i₁.1) % t = (e0.1 + i₂.1) % t := congrArg Fin.val heq
    ext
    have h1 := i₁.2; have h2 := i₂.2; have h0 := e0.2
    by_cases c1 : e0.1 + i₁.1 < t <;> by_cases c2 : e0.1 + i₂.1 < t
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
    · have : (e0.1 + i₂.1) % t = e0.1 + i₂.1 - t := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt c1, this] at hmod; omega
    · have : (e0.1 + i₁.1) % t = e0.1 + i₁.1 - t := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.mod_eq_of_lt c2] at hmod; omega
    · have m1 : (e0.1 + i₁.1) % t = e0.1 + i₁.1 - t := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have m2 : (e0.1 + i₂.1) % t = e0.1 + i₂.1 - t := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [m1, m2] at hmod; omega
  have hK_split : cv.K = ∑ s : Fin j, ∑ w ∈ range (r s), cv.k (cv.shift (e s) w) := by
    rw [hK_eq_shift, ← hk_sum_range,
      ← Fin.sum_univ_eq_sum_range
        (fun u => if hu : u < j then ∑ w ∈ range (r ⟨u, hu⟩), cv.k (cv.shift (e ⟨u, hu⟩) w) else 0) j]
    exact Finset.sum_congr rfl fun s _ => by rw [dif_pos s.2]
  have hr_le_M : ∀ s : Fin j, r s ≤ M := fun s => by
    have : r s ≤ ∑ u : Fin j, r u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  have hK_le_F : cv.K ≤ ∑ s : Fin j, F (r s) := by
    rw [hK_split]
    exact Finset.sum_le_sum fun s _ => hF_arc (e s) (r s) (he_lt s) (hr_le_M s)
  obtain ⟨s_max, hs_mem, hs_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin j)) r ⟨⟨0, hj1⟩, Finset.mem_univ _⟩
  have herase_card : ((Finset.univ : Finset (Fin j)).erase s_max).card = j - 1 := by
    rw [Finset.card_erase_of_mem hs_mem, Finset.card_fin]
  have hmax_bound : r s_max ≤ M - j + 1 := by
    have hrest_ge : j - 1 ≤ ∑ s ∈ Finset.univ.erase s_max, r s := by
      calc j - 1 = ∑ _s ∈ (Finset.univ : Finset (Fin j)).erase s_max, 1 := by
            rw [Finset.sum_const, herase_card, smul_eq_mul, mul_one]
        _ ≤ ∑ s ∈ Finset.univ.erase s_max, r s :=
            Finset.sum_le_sum fun s _ => hr_pos s
    have htot : r s_max + ∑ s ∈ Finset.univ.erase s_max, r s = t := by
      rw [Finset.add_sum_erase _ _ hs_mem, hr_sum]
    omega
  have hother_bound : ∀ s ∈ (Finset.univ : Finset (Fin j)).erase s_max, r s ≤ M / 2 := by
    intro s hs
    have hne : s ≠ s_max := (Finset.mem_erase.mp hs).1
    have hle_max : r s ≤ r s_max := hs_max s (Finset.mem_univ s)
    have hpair : r s + r s_max ≤ t := by
      rw [← hr_sum]
      have hsub : ({s, s_max} : Finset (Fin j)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ u ∈ ({s, s_max} : Finset (Fin j)), r u = r s + r s_max :=
        Finset.sum_pair hne
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  have hF_sum : ∑ s : Fin j, F (r s) ≤ F (M - j + 1) + (j - 1) * F (M / 2) := by
    rw [← Finset.add_sum_erase _ _ hs_mem]
    have h1 : F (r s_max) ≤ F (M - j + 1) := hF_mono _ _ hmax_bound (by omega)
    have h2 : ∑ s ∈ Finset.univ.erase s_max, F (r s) ≤ (j - 1) * F (M / 2) := by
      calc ∑ s ∈ Finset.univ.erase s_max, F (r s)
          ≤ ∑ _s ∈ (Finset.univ : Finset (Fin j)).erase s_max, F (M / 2) :=
            Finset.sum_le_sum fun s hs => hF_mono _ _ (hother_bound s hs) (Nat.div_le_self M 2)
        _ = (j - 1) * F (M / 2) := by
            rw [Finset.sum_const, herase_card, smul_eq_mul]
    exact Nat.add_le_add h1 h2
  exact hK_le_F.trans hF_sum

/-- Height grid `[72..100, 110, 120, 140, 160, 190, 220]` from `certificate.py`. -/
def heightGrid : List ℕ :=
  List.range' 72 29 ++ [110, 120, 140, 160, 190, 220]

/-- Precompute `(H, capacity caps H M)` across `heightGrid`. -/
def precomputeBounds (caps : List RiseCap) (M : ℕ) : List (ℕ × Array ℕ) :=
  heightGrid.map (fun H => (H, capacity caps H M))

/-- Fold helper for `rankHeight` parameterized by initial height `init`. -/
def rankHeightAux (init : ℕ) (fs : List (ℕ × Array ℕ)) (M a j : ℕ) : ℕ :=
  fs.foldl (fun cur hf =>
    let H := hf.1
    let f := hf.2
    if f.getD (M - j + 1) 0 + (j - 1) * f.getD (M / 2) 0 < a then H else cur) init

/-- Certified height lower bound for the `j`-th smallest valley (`1 ≤ j ≤ M`)
when `a ≤ K`. -/
def rankHeight (fs : List (ℕ × Array ℕ)) (M a j : ℕ) : ℕ :=
  rankHeightAux 71 fs M a j

/-- Computable integer numerator `∑_{j=1}^M 2^(220 - rankHeight j)` avoiding
per-term `ℚ` GCD normalization in the kernel. -/
def rankUpperNum (fs : List (ℕ × Array ℕ)) (M a : ℕ) : ℕ :=
  ((List.range M).map (fun idx => 2 ^ (220 - rankHeight fs M a (idx + 1)))).sum

/-- Computable rational upper bound `(∑_{j=1}^M 2^(220 - rankHeight j)) / 2^220`
on `∑ 1 / v_i`. -/
def rankUpperQ (fs : List (ℕ × Array ℕ)) (M a : ℕ) : ℚ :=
  (rankUpperNum fs M a : ℚ) / (2 : ℚ) ^ 220

private lemma foldl_rankHeight_sound {caps : List RiseCap} (hvalid : ∀ c ∈ caps, c.Valid)
    {t x M a j : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ 71)) (hx : 2 < x)
    (htM : t ≤ M) (hj1 : 1 ≤ j) (haK : a ≤ cv.K)
    (hs : List ℕ) (init : ℕ)
    (hinit : (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ init)).card < j) :
    (Finset.univ.filter (fun i : Fin t =>
      cv.v i < 2 ^ rankHeightAux init (hs.map (fun H => (H, capacity caps H M))) M a j)).card < j := by
  induction hs generalizing init with
  | nil => simpa [rankHeightAux] using hinit
  | cons H hs ih =>
    simp only [List.map_cons, rankHeightAux, List.foldl_cons]
    split_ifs with hcut
    · refine ih H ?_
      by_contra hge
      have hge' : j ≤ (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H)).card :=
        Nat.le_of_not_lt hge
      have hK_le := arc_split_bound cv htM hj1
        (fun u v huv hvM => capacity_mono caps H M huv hvM)
        (fun i r hiH hrM => capacity_arc_bound hvalid cv hV hx hiH hrM)
        hge'
      omega
    · exact ih init hinit

/-- **Rank upper bound theorem**: under `VerifiedBelow (2^71)` and valid `caps`,
if `t ≤ M` and `a ≤ cv.K`, then `∑ i : Fin t, 1 / (cv.v i : ℝ) ≤ rankUpperQ`. -/
theorem rankUpperQ_ge_valley_sum {caps : List RiseCap} (hvalid : ∀ c ∈ caps, c.Valid)
    {t x M a : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ 71)) (hx : 2 < x)
    (htM : t ≤ M) (haK : a ≤ cv.K) :
    ∑ i : Fin t, 1 / (cv.v i : ℝ) ≤
      ((rankUpperQ (precomputeBounds caps M) M a : ℚ) : ℝ) := by
  classical
  let fs := precomputeBounds caps M
  -- Sort the `t` distinct valley values in strictly increasing order.
  let img := (Finset.univ : Finset (Fin t)).image cv.v
  have himg_card : img.card = t := by
    rw [Finset.card_image_of_injective _ cv.inj, Finset.card_fin]
  let vs : Fin t ↪o ℕ := img.orderEmbOfFin himg_card
  have hsum_vs : ∑ i : Fin t, 1 / (cv.v i : ℝ) = ∑ idx : Fin t, 1 / (vs idx : ℝ) := by
    have h1 : ∑ i : Fin t, 1 / (cv.v i : ℝ) = ∑ val ∈ img, 1 / (val : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ hij => cv.inj hij)]
    have h2 : ∑ idx : Fin t, 1 / (vs idx : ℝ) = ∑ val ∈ img, 1 / (val : ℝ) := by
      have himg_eq : Finset.univ.image vs = img := by
        ext val
        simp [vs]
      rw [← himg_eq, Finset.sum_image (fun i _ j _ hij => vs.injective hij)]
    rw [h1, h2]
  have hvs_ge : ∀ idx : Fin t, 2 ^ rankHeight fs M a (idx.1 + 1) ≤ vs idx := by
    intro idx
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hbase : (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ 71)).card < idx.1 + 1 := by
      have hemp : Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ 71) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have := cv.valley_ge_of_verified hV hx i
        omega
      rw [hemp, Finset.card_empty]
      omega
    have hlt_card := foldl_rankHeight_sound hvalid cv hV hx htM (by omega) haK
      heightGrid 71 hbase
    change (Finset.univ.filter (fun i : Fin t =>
      cv.v i < 2 ^ rankHeight fs M a (idx.1 + 1))).card < idx.1 + 1 at hlt_card
    -- Yet `vs 0, ..., vs idx` give `idx.1 + 1` distinct valleys `< 2 ^ rankHeight ...`!
    let lowIdx : Finset (Fin t) := Finset.univ.filter (fun u : Fin t => u.1 ≤ idx.1)
    have hlow_card : lowIdx.card = idx.1 + 1 := by
      have hbij : lowIdx = (Finset.range (idx.1 + 1)).attach.image
          (fun u => ⟨u.1, lt_of_lt_of_le (Finset.mem_range.mp u.2) idx.2⟩) := by
        ext u
        simp only [lowIdx, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hle; exact ⟨u.1, by omega, rfl⟩
        · rintro ⟨w, hw, rfl⟩; dsimp only; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ heq
        ext
        exact congrArg Fin.val heq
    have himg_sub : lowIdx.image vs ⊆
        (Finset.univ.filter (fun i : Fin t =>
          cv.v i < 2 ^ rankHeight fs M a (idx.1 + 1))).image cv.v := by
      intro val hval
      rcases Finset.mem_image.mp hval with ⟨u, hu, rfl⟩
      have hu_le : u.1 ≤ idx.1 := (Finset.mem_filter.mp hu).2
      have hvs_le : vs u ≤ vs idx := vs.monotone hu_le
      have hvs_lt : vs u < 2 ^ rankHeight fs M a (idx.1 + 1) := lt_of_le_of_lt hvs_le hlt
      have hmem_img : vs u ∈ img := Finset.orderEmbOfFin_mem img himg_card u
      rcases Finset.mem_image.mp hmem_img with ⟨i, _, hi_eq⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi_eq⟩
      rwa [hi_eq]
    have hcard_le := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ vs.injective,
      Finset.card_image_of_injective _ cv.inj, hlow_card] at hcard_le
    omega
  rw [hsum_vs]
  have hstep1 : ∑ idx : Fin t, 1 / (vs idx : ℝ) ≤
      ∑ idx : Fin t, 1 / ((2 : ℝ) ^ rankHeight fs M a (idx.1 + 1)) := by
    refine Finset.sum_le_sum fun idx _ => ?_
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ rankHeight fs M a (idx.1 + 1) := by positivity
    have hleR : (2 : ℝ) ^ rankHeight fs M a (idx.1 + 1) ≤ (vs idx : ℝ) := by
      exact_mod_cast hvs_ge idx
    exact one_div_le_one_div_of_le hpow_pos hleR
  have hstep2 : ∑ idx : Fin t, 1 / ((2 : ℝ) ^ rankHeight fs M a (idx.1 + 1)) ≤
      ∑ idx ∈ range M, 1 / ((2 : ℝ) ^ rankHeight fs M a (idx + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => 1 / ((2 : ℝ) ^ rankHeight fs M a (idx + 1))) t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htM)
      (fun _ _ _ => by positivity)
  have hstep3 : ∑ idx ∈ range M, 1 / ((2 : ℝ) ^ rankHeight fs M a (idx + 1)) ≤
      (∑ idx ∈ range M, ((2 : ℝ) ^ (220 - rankHeight fs M a (idx + 1)))) / (2 : ℝ) ^ 220 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcast : ∀ n,
      (((((List.range n).map
        (fun idx => 2 ^ (220 - rankHeight fs M a (idx + 1)))).sum : ℕ) : ℝ)) =
      ∑ idx ∈ range n, ((2 : ℝ) ^ (220 - rankHeight fs M a (idx + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih,
        Finset.sum_range_succ]
      simp
  have hqcast : ((rankUpperQ fs M a : ℚ) : ℝ) =
      (∑ idx ∈ range M, ((2 : ℝ) ^ (220 - rankHeight fs M a (idx + 1)))) / (2 : ℝ) ^ 220 := by
    unfold rankUpperQ
    push_cast
    unfold rankUpperNum
    rw [hcast M]
  rw [hqcast]
  exact (hstep1.trans hstep2).trans hstep3

/-! ## Parameterized `(H0 eps : ℕ) (grid : List ℕ)` rank-cut upper bound -/

/-- Precompute `(H, capacityEps eps caps H M)` across any height `grid`. -/
def precomputeBoundsGen (eps : ℕ) (grid : List ℕ) (caps : List RiseCap) (M : ℕ) :
    List (ℕ × Array ℕ) :=
  grid.map (fun H => (H, capacityEps eps caps H M))

/-- Certified height lower bound for the `j`-th smallest valley starting from floor `H0`. -/
def rankHeightGen (H0 : ℕ) (fs : List (ℕ × Array ℕ)) (M a j : ℕ) : ℕ :=
  rankHeightAux H0 fs M a j

/-- Computable integer numerator `∑_{j=1}^M 2^(220 - rankHeightGen H0 fs M a j)`. -/
def rankUpperNumGen (H0 : ℕ) (fs : List (ℕ × Array ℕ)) (M a : ℕ) : ℕ :=
  ((List.range M).map (fun idx => 2 ^ (220 - rankHeightGen H0 fs M a (idx + 1)))).sum

/-- Computable rational upper bound `(rankUpperNumGen H0 fs M a : ℚ) / 2^220` on `∑ 1 / v_i`. -/
def rankUpperQGen (H0 : ℕ) (fs : List (ℕ × Array ℕ)) (M a : ℕ) : ℚ :=
  (rankUpperNumGen H0 fs M a : ℚ) / (2 : ℚ) ^ 220

private lemma foldl_rankHeightGen_sound {H0 eps : ℕ} {caps : List RiseCap}
    (hvalid : ∀ c ∈ caps, c.Valid)
    {t x M a j : ℕ} (cv : CycleValleys t x)
    (hver : VerifiedBelow (2 ^ H0))
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    (hx : 2 < x) (htM : t ≤ M) (hj1 : 1 ≤ j) (haK : a ≤ cv.K)
    (hs : List ℕ) (init : ℕ)
    (hinit : (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ init)).card < j) :
    (Finset.univ.filter (fun i : Fin t =>
      cv.v i < 2 ^ rankHeightAux init
        (hs.map (fun H => (H, capacityEps eps caps H M))) M a j)).card < j := by
  induction hs generalizing init with
  | nil => simpa [rankHeightAux] using hinit
  | cons H hs ih =>
    simp only [List.map_cons, rankHeightAux, List.foldl_cons]
    split_ifs with hcut
    · refine ih H ?_
      by_contra hge
      have hge' : j ≤ (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H)).card :=
        Nat.le_of_not_lt hge
      have hK_le := arc_split_bound cv htM hj1
        (fun u v huv hvM => capacityEps_mono eps caps H M huv hvM)
        (fun i r hiH hrM => capacityEps_arc_bound hvalid cv hver hx hslack hiH hrM)
        hge'
      omega
    · exact ih init hinit

/-- **Parameterized rank upper bound theorem**: under `VerifiedBelow (2 ^ H0)`, leg slack
`eps / 10^18`, and valid `caps`, if `t ≤ M` and `a ≤ cv.K`, then
`∑ i : Fin t, 1 / (cv.v i : ℝ) ≤ rankUpperQGen H0 (precomputeBoundsGen eps grid caps M) M a`. -/
theorem rankUpperQGen_ge_valley_sum (H0 eps : ℕ) (grid : List ℕ)
    (_hgrid : ∀ H ∈ grid, H ≤ 220)
    {caps : List RiseCap} (hvalid : ∀ c ∈ caps, c.Valid)
    {t x M a : ℕ} (cv : CycleValleys t x)
    (hver : VerifiedBelow (2 ^ H0))
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    (hx : 2 < x) (htM : t ≤ M) (haK : a ≤ cv.K) :
    ∑ i : Fin t, 1 / (cv.v i : ℝ) ≤
      ((rankUpperQGen H0 (precomputeBoundsGen eps grid caps M) M a : ℚ) : ℝ) := by
  classical
  let fs := precomputeBoundsGen eps grid caps M
  let img := (Finset.univ : Finset (Fin t)).image cv.v
  have himg_card : img.card = t := by
    rw [Finset.card_image_of_injective _ cv.inj, Finset.card_fin]
  let vs : Fin t ↪o ℕ := img.orderEmbOfFin himg_card
  have hsum_vs : ∑ i : Fin t, 1 / (cv.v i : ℝ) = ∑ idx : Fin t, 1 / (vs idx : ℝ) := by
    have h1 : ∑ i : Fin t, 1 / (cv.v i : ℝ) = ∑ val ∈ img, 1 / (val : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ hij => cv.inj hij)]
    have h2 : ∑ idx : Fin t, 1 / (vs idx : ℝ) = ∑ val ∈ img, 1 / (val : ℝ) := by
      have himg_eq : Finset.univ.image vs = img := by
        ext val
        simp [vs]
      rw [← himg_eq, Finset.sum_image (fun i _ j _ hij => vs.injective hij)]
    rw [h1, h2]
  have hvs_ge : ∀ idx : Fin t, 2 ^ rankHeightGen H0 fs M a (idx.1 + 1) ≤ vs idx := by
    intro idx
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hbase : (Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H0)).card < idx.1 + 1 := by
      have hemp : Finset.univ.filter (fun i : Fin t => cv.v i < 2 ^ H0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have := cv.valley_ge_of_verified hver hx i
        omega
      rw [hemp, Finset.card_empty]
      omega
    have hlt_card := foldl_rankHeightGen_sound hvalid cv hver hslack hx htM (by omega) haK
      grid H0 hbase
    change (Finset.univ.filter (fun i : Fin t =>
      cv.v i < 2 ^ rankHeightGen H0 fs M a (idx.1 + 1))).card < idx.1 + 1 at hlt_card
    let lowIdx : Finset (Fin t) := Finset.univ.filter (fun u : Fin t => u.1 ≤ idx.1)
    have hlow_card : lowIdx.card = idx.1 + 1 := by
      have hbij : lowIdx = (Finset.range (idx.1 + 1)).attach.image
          (fun u => ⟨u.1, lt_of_lt_of_le (Finset.mem_range.mp u.2) idx.2⟩) := by
        ext u
        simp only [lowIdx, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hle; exact ⟨u.1, by omega, rfl⟩
        · rintro ⟨w, hw, rfl⟩; dsimp only; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ heq
        ext
        exact congrArg Fin.val heq
    have himg_sub : lowIdx.image vs ⊆
        (Finset.univ.filter (fun i : Fin t =>
          cv.v i < 2 ^ rankHeightGen H0 fs M a (idx.1 + 1))).image cv.v := by
      intro val hval
      rcases Finset.mem_image.mp hval with ⟨u, hu, rfl⟩
      have hu_le : u.1 ≤ idx.1 := (Finset.mem_filter.mp hu).2
      have hvs_le : vs u ≤ vs idx := vs.monotone hu_le
      have hvs_lt : vs u < 2 ^ rankHeightGen H0 fs M a (idx.1 + 1) := lt_of_le_of_lt hvs_le hlt
      have hmem_img : vs u ∈ img := Finset.orderEmbOfFin_mem img himg_card u
      rcases Finset.mem_image.mp hmem_img with ⟨i, _, hi_eq⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi_eq⟩
      rwa [hi_eq]
    have hcard_le := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ vs.injective,
      Finset.card_image_of_injective _ cv.inj, hlow_card] at hcard_le
    omega
  rw [hsum_vs]
  have hstep1 : ∑ idx : Fin t, 1 / (vs idx : ℝ) ≤
      ∑ idx : Fin t, 1 / ((2 : ℝ) ^ rankHeightGen H0 fs M a (idx.1 + 1)) := by
    refine Finset.sum_le_sum fun idx _ => ?_
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ rankHeightGen H0 fs M a (idx.1 + 1) := by positivity
    have hleR : (2 : ℝ) ^ rankHeightGen H0 fs M a (idx.1 + 1) ≤ (vs idx : ℝ) := by
      exact_mod_cast hvs_ge idx
    exact one_div_le_one_div_of_le hpow_pos hleR
  have hstep2 : ∑ idx : Fin t, 1 / ((2 : ℝ) ^ rankHeightGen H0 fs M a (idx.1 + 1)) ≤
      ∑ idx ∈ range M, 1 / ((2 : ℝ) ^ rankHeightGen H0 fs M a (idx + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => 1 / ((2 : ℝ) ^ rankHeightGen H0 fs M a (idx + 1))) t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htM)
      (fun _ _ _ => by positivity)
  have hstep3 : ∑ idx ∈ range M, 1 / ((2 : ℝ) ^ rankHeightGen H0 fs M a (idx + 1)) ≤
      (∑ idx ∈ range M, ((2 : ℝ) ^ (220 - rankHeightGen H0 fs M a (idx + 1)))) / (2 : ℝ) ^ 220 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcast : ∀ n,
      (((((List.range n).map
        (fun idx => 2 ^ (220 - rankHeightGen H0 fs M a (idx + 1)))).sum : ℕ) : ℝ)) =
      ∑ idx ∈ range n, ((2 : ℝ) ^ (220 - rankHeightGen H0 fs M a (idx + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih,
        Finset.sum_range_succ]
      simp
  have hqcast : ((rankUpperQGen H0 fs M a : ℚ) : ℝ) =
      (∑ idx ∈ range M, ((2 : ℝ) ^ (220 - rankHeightGen H0 fs M a (idx + 1)))) / (2 : ℝ) ^ 220 := by
    unfold rankUpperQGen
    push_cast
    unfold rankUpperNumGen
    rw [hcast M]
  rw [hqcast]
  exact (hstep1.trans hstep2).trans hstep3

end MCycles
end Collatz
