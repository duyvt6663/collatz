import Collatz.MCycles.RankCut

/-!
# Linear-time kernel evaluation for `capacity` and `rankUpperQ`

Provides pure-`ℕ`, reversed-list, `Nat.casesOn`-forced evaluators for `capacity`
and `rankUpperNum` across all Farey intervals simultaneously, together with
exact equality proofs linking them to `RankCut.precomputeBounds` and
`RankCut.rankUpperQ`. This allows `decide +kernel` to certify `M = 91` (zero
tables) and `M = 111` (`shortCaps`) in seconds inside Lean's kernel.
-/

namespace Collatz
namespace MCycles

set_option exponentiation.threshold 500

/-- Force `x : ℕ` to a `NatLit` literal via `Nat.casesOn` (`reduce_nat_rec` in Lean's
C++ kernel) before substituting into `k`. -/
def forceNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn x (k 0) (fun n => k (Nat.succ n))

@[simp] lemma forceNat_eq {α : Type} (x : ℕ) (k : ℕ → α) :
    forceNat x k = k x := by
  cases x <;> rfl

/-- Force every element of a `List ℕ` to a `NatLit` literal once. -/
def forceNatList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k =>
    forceNat x fun x' =>
      forceNatList xs fun xs' => k (x' :: xs')

@[simp] lemma forceNatList_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) :
    forceNatList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [forceNatList, ih]

/-- Direct `List` lookup defaulting to `0` without computing `xs.length`. -/
def listAt0 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listAt0 xs n

lemma listAt0_eq_getD (xs : List ℕ) (n : ℕ) :
    listAt0 xs n = xs.getD n 0 := by
  induction xs generalizing n with
  | nil => simp [listAt0]
  | cons x xs ih =>
    cases n with
    | zero => simp [listAt0]
    | succ n => simpa [listAt0] using ih n

private lemma toArray_getD_eq' (xs : List ℕ) (idx : ℕ) :
    xs.toArray.getD idx 0 = xs.getD idx 0 := by
  by_cases h : idx < xs.length
  · simp [Array.getD, List.getD, h]
  · simp [Array.getD, List.getD, h]

lemma array_getD_eq_toList_getD (f : Array ℕ) (idx : ℕ) :
    f.getD idx 0 = f.toList.getD idx 0 := by
  rw [← toArray_getD_eq', Array.toArray_toList]

private lemma listAt0_reverse_eq_getD (f : Array ℕ) (s r : ℕ)
    (hsz : f.size = s) (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    listAt0 f.toList.reverse (r - 1) = f.getD (s - r) 0 := by
  have hlen : f.toList.length = s := by simpa using hsz
  have hlt_rev : r - 1 < f.toList.reverse.length := by
    rw [List.length_reverse, hlen]; omega
  have hlt_fwd : s - r < f.toList.length := by omega
  rw [listAt0_eq_getD, array_getD_eq_toList_getD]
  simp only [List.getD, List.getElem?_eq_getElem hlt_rev, List.getElem?_eq_getElem hlt_fwd,
    Option.getD_some, List.getElem_reverse]
  congr 1
  omega

/-- Natural-number scale `10^18` and slope `584962500721156182`.
Keep `natR` on the left of `*` (`natR * H`, `natR * (N + i)`) so symbolic `Nat.mul`
never unfolds Peano recursion on `10^18`. -/
def natR : ℕ := 10 ^ 18
def natG : ℕ := 584962500721156182

private lemma nat_scaled_div_eq (H i fi : ℕ) :
    (natR * H + natG * fi + i) / natR - i =
      (scaledHeightNum H i fi / capScale).toNat := by
  let A : ℕ := natR * H + natG * fi + i
  have hZ : scaledHeightNum H i fi = (A : ℤ) + (-(i : ℤ)) * (natR : ℤ) := by
    unfold scaledHeightNum capScale capSlope A natR natG
    push_cast
    ring
  have hdiv : scaledHeightNum H i fi / capScale = ((A / natR : ℕ) : ℤ) - (i : ℤ) := by
    rw [hZ]
    change ((A : ℤ) + (-(i : ℤ)) * (natR : ℤ)) / (natR : ℤ) = ((A / natR : ℕ) : ℤ) - (i : ℤ)
    rw [Int.add_mul_ediv_right _ _ (by decide : (natR : ℤ) ≠ 0)]
    have hq : (A : ℤ) / (natR : ℤ) = ((A / natR : ℕ) : ℤ) := by
      unfold natR; exact_mod_cast rfl
    omega
  rw [hdiv]
  change A / natR - i = (((A / natR : ℕ) : ℤ) - (i : ℤ)).toNat
  omega

private lemma nat_scaled_le_iff (H i fi N : ℕ) :
    natR * H + natG * fi + i ≤ natR * (N + i) ↔
      scaledHeightNum H i fi ≤ (N : ℤ) * capScale := by
  have hcast : natR * H + natG * fi + i ≤ natR * (N + i) ↔
      ((natR * H + natG * fi + i : ℕ) : ℤ) ≤ ((natR * (N + i) : ℕ) : ℤ) := by
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [hcast]
  unfold scaledHeightNum capScale capSlope natR natG
  push_cast
  constructor <;> intro h <;> linarith

/-- Reversed-list pure-`ℕ` DP loop matching `capacityRawAux`. -/
def dpRev (caps : List RiseCap) (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, rev => rev
  | rem + 1, s, rev =>
    let i1 := s - 1
    let fi1 := listAt0 rev 0
    let a1 := natR * H + natG * fi1 + i1
    forceNat (fi1 + (a1 / natR - i1)) fun cand1 =>
      let best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := listAt0 rev (c.r - 1)
          if natR * H + natG * fi + idx ≤ natR * (c.N + idx) then
            forceNat (min acc (fi + c.B)) id
          else acc
        else acc) cand1
      forceNat best fun b =>
        dpRev caps H rem (s + 1) (b :: rev)

private lemma dpRev_foldl_eq (caps : List RiseCap) (H s : ℕ) (f : Array ℕ)
    (hsz : f.size = s) (init : ℕ) :
    caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ s then
        let idx := s - c.r
        let fi := listAt0 f.toList.reverse (c.r - 1)
        if natR * H + natG * fi + idx ≤ natR * (c.N + idx) then
          forceNat (min acc (fi + c.B)) id
        else acc
      else acc) init =
    caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ s then
        let i := s - c.r
        let fi := f.getD i 0
        let y := scaledHeightNum H i fi
        if y ≤ (c.N : ℤ) * capScale then
          fastMin acc (fi + c.B)
        else acc
      else acc) init := by
  induction caps generalizing init with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hstep :
        (if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := listAt0 f.toList.reverse (c.r - 1)
          if natR * H + natG * fi + idx ≤ natR * (c.N + idx) then
            forceNat (min init (fi + c.B)) id
          else init
        else init) =
        (if 1 ≤ c.r ∧ c.r ≤ s then
          let i := s - c.r
          let fi := f.getD i 0
          let y := scaledHeightNum H i fi
          if y ≤ (c.N : ℤ) * capScale then
            fastMin init (fi + c.B)
          else init
        else init) := by
      dsimp only
      by_cases hr : 1 ≤ c.r ∧ c.r ≤ s
      · rw [if_pos hr, if_pos hr]
        have hfi : listAt0 f.toList.reverse (c.r - 1) = f.getD (s - c.r) 0 :=
          listAt0_reverse_eq_getD f s c.r hsz hr.1 hr.2
        rw [hfi]
        by_cases hy : scaledHeightNum H (s - c.r) (f.getD (s - c.r) 0) ≤ (c.N : ℤ) * capScale
        · have hyN : natR * H + natG * f.getD (s - c.r) 0 + (s - c.r) ≤
              natR * (c.N + (s - c.r)) := (nat_scaled_le_iff ..).mpr hy
          rw [if_pos hyN, if_pos hy, forceNat_eq, id_eq, fastMin_eq]
        · have hyN : ¬ (natR * H + natG * f.getD (s - c.r) 0 + (s - c.r) ≤
              natR * (c.N + (s - c.r))) := fun h => hy ((nat_scaled_le_iff ..).mp h)
          rw [if_neg hyN, if_neg hy]
      · rw [if_neg hr, if_neg hr]
    rw [hstep]
    exact ih _

private lemma dpRev_reverse_eq (caps : List RiseCap) (H limit : ℕ) :
    ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (dpRev caps H rem (limit - rem + 1) f.toList.reverse).reverse =
        (capacityRawAux caps H limit rem f).toList := by
  intro rem
  induction rem with
  | zero =>
    intro f _ _
    simp [dpRev, capacityRawAux]
  | succ rem ih =>
    intro f hrem hf
    have hs_eq : limit - (rem + 1) + 1 = limit - rem := by omega
    rw [hs_eq] at hf ⊢
    rw [dpRev, capacityRawAux]
    dsimp only
    rw [forceNat_eq, forceNat_eq, withEvalNat_eq, withEvalNat_eq]
    have h1le : 1 ≤ limit - rem := by omega
    have hfi1 : listAt0 f.toList.reverse 0 = f.getD (limit - rem - 1) 0 :=
      listAt0_reverse_eq_getD f (limit - rem) 1 hf le_rfl h1le
    rw [hfi1, nat_scaled_div_eq]
    rw [dpRev_foldl_eq caps H (limit - rem) f hf]
    set best := caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ limit - rem then
        let i := limit - rem - c.r
        let fi := f.getD i 0
        let y := scaledHeightNum H i fi
        if y ≤ (c.N : ℤ) * capScale then
          fastMin acc (fi + c.B)
        else acc
      else acc)
      (f.getD (limit - rem - 1) 0 +
        (scaledHeightNum H (limit - rem - 1) (f.getD (limit - rem - 1) 0) / capScale).toNat)
    have hrev_push : best :: f.toList.reverse = (f.push best).toList.reverse := by
      rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev_push]
    exact ih (f.push best) (by omega) (by rw [Array.size_push, hf])

/-- Fast prefix-maximum pass using `forceNat`. -/
def fastPrefixMax : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cur, x :: xs =>
    forceNat (max cur x) fun m => m :: fastPrefixMax m xs

private lemma fastPrefixMax_eq (cur : ℕ) (xs : List ℕ) :
    fastPrefixMax cur xs = prefixMaxList cur xs := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x xs ih => simp [fastPrefixMax, prefixMaxList, ih]

/-- Fast pure-`ℕ` computation of `(capacity caps H limit).toList`. -/
def fastCapacityList (caps : List RiseCap) (H limit : ℕ) : List ℕ :=
  fastPrefixMax 0 (dpRev caps H limit 1 [0]).reverse

lemma fastCapacityList_eq (caps : List RiseCap) (H limit : ℕ) :
    fastCapacityList caps H limit = (capacity caps H limit).toList := by
  unfold fastCapacityList capacity capacityRaw
  rw [fastPrefixMax_eq]
  change prefixMaxList 0 (dpRev caps H limit 1 [0]).reverse =
    prefixMaxList 0 (capacityRawAux caps H limit limit #[0]).toList
  have h0 : limit - limit + 1 = 1 := by omega
  have hrev := dpRev_reverse_eq caps H limit limit #[0] le_rfl (by simp)
  simpa [h0] using congrArg (prefixMaxList 0) hrev

/-- Build `[f_M + 0*fHalf, f_{M-1} + 1*fHalf, ..., f_1 + (M-1)*fHalf]` in `O(M)`
without list indexing. -/
def buildThresh (fHalf : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j1, x :: xs =>
    forceNat (x + j1 * fHalf) fun t => t :: buildThresh fHalf (j1 + 1) xs

private lemma buildThresh_length (fHalf j1 : ℕ) (xs : List ℕ) :
    (buildThresh fHalf j1 xs).length = xs.length := by
  induction xs generalizing j1 with
  | nil => rfl
  | cons x xs ih => simp [buildThresh, ih]

private lemma buildThresh_getD (fHalf j1 : ℕ) (xs : List ℕ) {idx : ℕ}
    (hidx : idx < xs.length) :
    (buildThresh fHalf j1 xs).getD idx 0 = xs.getD idx 0 + (j1 + idx) * fHalf := by
  induction xs generalizing j1 idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero => simp [buildThresh]
    | succ idx =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
      simp only [buildThresh, forceNat_eq, List.getD_cons_succ, ih (j1 + 1) hidx]
      ring

/-- Threshold list of length `M` for height `H`. -/
def threshOf (caps : List RiseCap) (M H : ℕ) : List ℕ :=
  let fFwd := fastCapacityList caps H M
  forceNat (listAt0 fFwd (M / 2)) fun fh =>
    buildThresh fh 0 fFwd.tail.reverse

private lemma threshOf_length (caps : List RiseCap) (M H : ℕ) :
    (threshOf caps M H).length = M := by
  unfold threshOf
  simp only [forceNat_eq, buildThresh_length, List.length_reverse, List.length_tail,
    fastCapacityList_eq, Array.length_toList, capacity_size]
  omega

private lemma threshOf_getD (caps : List RiseCap) (M H : ℕ) {idx : ℕ} (hidx : idx < M) :
    (threshOf caps M H).getD idx 0 =
      (capacity caps H M).getD (M - (idx + 1) + 1) 0 +
        idx * (capacity caps H M).getD (M / 2) 0 := by
  unfold threshOf
  dsimp only
  rw [forceNat_eq]
  set f := capacity caps H M
  have hfl : fastCapacityList caps H M = f.toList := fastCapacityList_eq caps H M
  rw [hfl, listAt0_eq_getD, ← array_getD_eq_toList_getD f (M / 2)]
  have hlen_f : f.toList.length = M + 1 := by
    rw [Array.length_toList, capacity_size]
  have hlen_tr : f.toList.tail.reverse.length = M := by
    rw [List.length_reverse, List.length_tail, hlen_f]; omega
  rw [buildThresh_getD _ 0 _ (by rw [hlen_tr]; exact hidx), zero_add]
  congr 1
  rw [array_getD_eq_toList_getD f (M - (idx + 1) + 1)]
  cases hlist : f.toList with
  | nil => rw [hlist] at hlen_f; simp at hlen_f
  | cons x0 xs =>
    rw [hlist, List.length_cons] at hlen_f
    have hxs_len : xs.length = M := by omega
    have hlt_rev : idx < xs.reverse.length := by rw [List.length_reverse, hxs_len]; exact hidx
    have hlt_cons : M - (idx + 1) + 1 < (x0 :: xs).length := by simp [hxs_len]; omega
    simp only [List.tail_cons, List.getD, List.getElem?_eq_getElem hlt_rev,
      List.getElem?_eq_getElem hlt_cons, Option.getD_some, List.getElem_reverse]
    have hpos : M - (idx + 1) + 1 = (M - 1 - idx) + 1 := by omega
    simp only [hpos, List.getElem_cons_succ, hxs_len]

/-- Pointwise rank-height update across all `M` valley ranks. -/
def updateRanks (H a : ℕ) : List ℕ → List ℕ → List ℕ
  | t :: ts, h :: hs => (if t < a then H else h) :: updateRanks H a ts hs
  | _, _ => []

private lemma updateRanks_length (H a : ℕ) (ts hs : List ℕ) (hlen : ts.length = hs.length) :
    (updateRanks H a ts hs).length = hs.length := by
  induction ts generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [updateRanks, ih hs hlen]

private lemma updateRanks_getD (H a : ℕ) (ts hs : List ℕ) (hlen : ts.length = hs.length)
    {idx : ℕ} (hidx : idx < hs.length) :
    (updateRanks H a ts hs).getD idx 0 =
      if ts.getD idx 0 < a then H else hs.getD idx 0 := by
  induction ts generalizing hs idx with
  | nil =>
    cases hs <;> simp at hlen hidx
  | cons t ts ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases idx with
      | zero => simp [updateRanks]
      | succ idx =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
        simpa [updateRanks] using ih hs hlen hidx

private lemma foldl_updateRanks_eq (caps : List RiseCap) (M a : ℕ) :
    ∀ (gs : List ℕ) (hs : List ℕ), hs.length = M →
      let out := gs.foldl (fun cur H => updateRanks H a (threshOf caps M H) cur) hs
      out.length = M ∧
        ∀ idx < M, out.getD idx 0 =
          rankHeightAux (hs.getD idx 0) (gs.map (fun H => (H, capacity caps H M))) M a (idx + 1) := by
  intro gs
  induction gs with
  | nil =>
    intro hs hlen
    exact ⟨hlen, fun _ _ => rfl⟩
  | cons H gs ih =>
    intro hs hlen
    have htr_len : (threshOf caps M H).length = hs.length := by
      rw [threshOf_length, hlen]
    have hnext_len : (updateRanks H a (threshOf caps M H) hs).length = M := by
      rw [updateRanks_length H a _ _ htr_len, hlen]
    obtain ⟨hout_len, hout_get⟩ := ih (updateRanks H a (threshOf caps M H) hs) hnext_len
    refine ⟨hout_len, fun idx hidx => ?_⟩
    simp only [List.foldl_cons, List.map_cons, rankHeightAux]
    rw [hout_get idx hidx, updateRanks_getD H a _ _ htr_len (by rw [hlen]; exact hidx),
      threshOf_getD caps M H hidx]
    have hsub : idx + 1 - 1 = idx := by omega
    rw [hsub]
    rfl

/-- Single-pass evaluation of `(row, rankUpperNum (precomputeBounds caps M) M row.a)`
for all `row ∈ rows`, computing each `threshOf caps M H` only once across all rows. -/
def fastRowRankNums (caps : List RiseCap) (M : ℕ) (rows : List FareyRow) :
    List (FareyRow × ℕ) :=
  let initPairs := rows.map (fun r => (r, List.replicate M 71))
  let finalPairs := heightGrid.foldl (fun pairs H =>
    forceNatList (threshOf caps M H) fun thresh =>
      pairs.map (fun p => (p.1, updateRanks H p.1.a thresh p.2))) initPairs
  finalPairs.map (fun p => (p.1, (p.2.map (fun h => 2 ^ (220 - h))).sum))

private lemma foldl_pairs_eq (caps : List RiseCap) (M : ℕ) :
    ∀ (gs : List ℕ) (pairs : List (FareyRow × List ℕ)),
      gs.foldl (fun ps H =>
        forceNatList (threshOf caps M H) fun thresh =>
          ps.map (fun p => (p.1, updateRanks H p.1.a thresh p.2))) pairs =
      pairs.map (fun p =>
        (p.1, gs.foldl (fun hs H => updateRanks H p.1.a (threshOf caps M H) hs) p.2)) := by
  intro gs
  induction gs with
  | nil =>
    intro pairs
    simp
  | cons H gs ih =>
    intro pairs
    rw [List.foldl_cons, forceNatList_eq, ih, List.map_map]
    rfl

lemma fastRowRankNums_eq (caps : List RiseCap) (M : ℕ) (rows : List FareyRow) :
    fastRowRankNums caps M rows =
      rows.map (fun r => (r, rankUpperNum (precomputeBounds caps M) M r.a)) := by
  unfold fastRowRankNums
  dsimp only
  rw [foldl_pairs_eq, List.map_map, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  have hrep_len : (List.replicate M 71).length = M := List.length_replicate ..
  obtain ⟨hlen, hget⟩ :=
    foldl_updateRanks_eq caps M row.a heightGrid (List.replicate M 71) hrep_len
  let hsFinal :=
    heightGrid.foldl (fun cur H => updateRanks H row.a (threshOf caps M H) cur)
      (List.replicate M 71)
  change hsFinal.length = M at hlen
  change ∀ idx < M, hsFinal.getD idx 0 =
    rankHeightAux ((List.replicate M 71).getD idx 0)
      (heightGrid.map (fun H => (H, capacity caps H M))) M row.a (idx + 1) at hget
  unfold rankUpperNum
  congr 1
  have hlen_map :
      (hsFinal.map (fun h => 2 ^ (220 - h))).length =
        ((List.range M).map (fun idx =>
          2 ^ (220 - rankHeight (precomputeBounds caps M) M row.a (idx + 1)))).length := by
    rw [List.length_map, List.length_map, List.length_range, hlen]
  refine List.ext_getElem hlen_map fun idx h1 h2 => ?_
  have hidxM : idx < M := by
    simpa [List.length_map, List.length_range] using h2
  have hidxL : idx < hsFinal.length := by
    rw [hlen]; exact hidxM
  have hrep_lt : idx < (List.replicate M 71).length := by
    rw [hrep_len]; exact hidxM
  have hrep_get : (List.replicate M 71).getD idx 0 = 71 := by
    simp [List.getD, List.getElem?_eq_getElem hrep_lt]
  have hgd : hsFinal.getD idx 0 = hsFinal[idx]'hidxL := by
    simp [List.getD, List.getElem?_eq_getElem hidxL]
  have hval : hsFinal[idx]'hidxL = rankHeight (precomputeBounds caps M) M row.a (idx + 1) := by
    rw [← hgd, hget idx hidxM, hrep_get]
    rfl
  simp only [List.getElem_map, List.getElem_range]
  change 2 ^ (220 - hsFinal[idx]'hidxL) =
    2 ^ (220 - rankHeight (precomputeBounds caps M) M row.a (idx + 1))
  rw [hval]

/-- Fast check of `(num : ℚ) / 2^220 ≤ row.lowerQ` across pre-evaluated `(row, num)` pairs. -/
def checkFastPairs : List (FareyRow × ℕ) → Bool
  | [] => true
  | (row, num) :: rest =>
    decide ((num : ℚ) / (2 : ℚ) ^ 220 ≤ row.lowerQ) && checkFastPairs rest

lemma checkFastPairs_mem {pairs : List (FareyRow × ℕ)} (h : checkFastPairs pairs = true)
    {row : FareyRow} {num : ℕ} (hmem : (row, num) ∈ pairs) :
    (num : ℚ) / (2 : ℚ) ^ 220 ≤ row.lowerQ := by
  induction pairs with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨r, n⟩
    simp only [checkFastPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with heq | hps
    · cases heq; exact h.1
    · exact ih h.2 hps

/-! ## Parameterized `(H0 eps : ℕ) (grid : List ℕ)` linear-time kernel evaluator -/

private lemma nat_scaled_div_eq_eps (eps H i fi : ℕ) :
    (natR * H + natG * fi + eps * i) / natR - i =
      (scaledHeightNumEps eps H i fi / capScale).toNat := by
  let A : ℕ := natR * H + natG * fi + eps * i
  have hZ : scaledHeightNumEps eps H i fi = (A : ℤ) + (-(i : ℤ)) * (natR : ℤ) := by
    unfold scaledHeightNumEps capScale capSlope A natR natG
    push_cast
    ring
  have hdiv : scaledHeightNumEps eps H i fi / capScale = ((A / natR : ℕ) : ℤ) - (i : ℤ) := by
    rw [hZ]
    change ((A : ℤ) + (-(i : ℤ)) * (natR : ℤ)) / (natR : ℤ) = ((A / natR : ℕ) : ℤ) - (i : ℤ)
    rw [Int.add_mul_ediv_right _ _ (by decide : (natR : ℤ) ≠ 0)]
    have hq : (A : ℤ) / (natR : ℤ) = ((A / natR : ℕ) : ℤ) := by
      unfold natR; exact_mod_cast rfl
    omega
  rw [hdiv]
  change A / natR - i = (((A / natR : ℕ) : ℤ) - (i : ℤ)).toNat
  omega

private lemma nat_scaled_le_iff_eps (eps H i fi N : ℕ) :
    natR * H + natG * fi + eps * i ≤ natR * (N + i) ↔
      scaledHeightNumEps eps H i fi ≤ capScale * (N : ℤ) := by
  have hcast : natR * H + natG * fi + eps * i ≤ natR * (N + i) ↔
      ((natR * H + natG * fi + eps * i : ℕ) : ℤ) ≤ ((natR * (N + i) : ℕ) : ℤ) := by
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [hcast]
  unfold scaledHeightNumEps capScale capSlope natR natG
  push_cast
  constructor <;> intro h <;> linarith

/-- Reversed-list pure-`ℕ` DP loop matching `capacityRawAuxEps`. -/
def dpRevEps (eps : ℕ) (caps : List RiseCap) (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, rev => rev
  | rem + 1, s, rev =>
    let i1 := s - 1
    let fi1 := listAt0 rev 0
    let a1 := natR * H + natG * fi1 + eps * i1
    forceNat (fi1 + (a1 / natR - i1)) fun cand1 =>
      let best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := listAt0 rev (c.r - 1)
          if natR * H + natG * fi + eps * idx ≤ natR * (c.N + idx) then
            forceNat (min acc (fi + c.B)) id
          else acc
        else acc) cand1
      forceNat best fun b =>
        dpRevEps eps caps H rem (s + 1) (b :: rev)

private lemma dpRevEps_foldl_eq (eps : ℕ) (caps : List RiseCap) (H s : ℕ) (f : Array ℕ)
    (hsz : f.size = s) (init : ℕ) :
    caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ s then
        let idx := s - c.r
        let fi := listAt0 f.toList.reverse (c.r - 1)
        if natR * H + natG * fi + eps * idx ≤ natR * (c.N + idx) then
          forceNat (min acc (fi + c.B)) id
        else acc
      else acc) init =
    caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ s then
        let i := s - c.r
        let fi := f.getD i 0
        let y := scaledHeightNumEps eps H i fi
        if y ≤ capScale * (c.N : ℤ) then
          fastMin acc (fi + c.B)
        else acc
      else acc) init := by
  induction caps generalizing init with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hstep :
        (if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := listAt0 f.toList.reverse (c.r - 1)
          if natR * H + natG * fi + eps * idx ≤ natR * (c.N + idx) then
            forceNat (min init (fi + c.B)) id
          else init
        else init) =
        (if 1 ≤ c.r ∧ c.r ≤ s then
          let i := s - c.r
          let fi := f.getD i 0
          let y := scaledHeightNumEps eps H i fi
          if y ≤ capScale * (c.N : ℤ) then
            fastMin init (fi + c.B)
          else init
        else init) := by
      dsimp only
      by_cases hr : 1 ≤ c.r ∧ c.r ≤ s
      · rw [if_pos hr, if_pos hr]
        have hfi : listAt0 f.toList.reverse (c.r - 1) = f.getD (s - c.r) 0 :=
          listAt0_reverse_eq_getD f s c.r hsz hr.1 hr.2
        rw [hfi]
        by_cases hy : scaledHeightNumEps eps H (s - c.r) (f.getD (s - c.r) 0) ≤ capScale * (c.N : ℤ)
        · have hyN : natR * H + natG * f.getD (s - c.r) 0 + eps * (s - c.r) ≤
              natR * (c.N + (s - c.r)) := (nat_scaled_le_iff_eps ..).mpr hy
          rw [if_pos hyN, if_pos hy, forceNat_eq, id_eq, fastMin_eq]
        · have hyN : ¬ (natR * H + natG * f.getD (s - c.r) 0 + eps * (s - c.r) ≤
              natR * (c.N + (s - c.r))) := fun h => hy ((nat_scaled_le_iff_eps ..).mp h)
          rw [if_neg hyN, if_neg hy]
      · rw [if_neg hr, if_neg hr]
    rw [hstep]
    exact ih _

private lemma dpRevEps_reverse_eq (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) :
    ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (dpRevEps eps caps H rem (limit - rem + 1) f.toList.reverse).reverse =
        (capacityRawAuxEps eps caps H limit rem f).toList := by
  intro rem
  induction rem with
  | zero =>
    intro f _ _
    simp [dpRevEps, capacityRawAuxEps]
  | succ rem ih =>
    intro f hrem hf
    have hs_eq : limit - (rem + 1) + 1 = limit - rem := by omega
    rw [hs_eq] at hf ⊢
    rw [dpRevEps, capacityRawAuxEps]
    dsimp only
    rw [forceNat_eq, forceNat_eq, withEvalNat_eq, withEvalNat_eq]
    have h1le : 1 ≤ limit - rem := by omega
    have hfi1 : listAt0 f.toList.reverse 0 = f.getD (limit - rem - 1) 0 :=
      listAt0_reverse_eq_getD f (limit - rem) 1 hf le_rfl h1le
    rw [hfi1, nat_scaled_div_eq_eps]
    rw [dpRevEps_foldl_eq eps caps H (limit - rem) f hf]
    set best := caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ limit - rem then
        let i := limit - rem - c.r
        let fi := f.getD i 0
        let y := scaledHeightNumEps eps H i fi
        if y ≤ capScale * (c.N : ℤ) then
          fastMin acc (fi + c.B)
        else acc
      else acc)
      (f.getD (limit - rem - 1) 0 +
        (scaledHeightNumEps eps H (limit - rem - 1) (f.getD (limit - rem - 1) 0) / capScale).toNat)
    have hrev_push : best :: f.toList.reverse = (f.push best).toList.reverse := by
      rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev_push]
    exact ih (f.push best) (by omega) (by rw [Array.size_push, hf])

/-- Fast pure-`ℕ` computation of `(capacityEps eps caps H limit).toList`. -/
def fastCapacityListEps (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) : List ℕ :=
  fastPrefixMax 0 (dpRevEps eps caps H limit 1 [0]).reverse

lemma fastCapacityListEps_eq (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) :
    fastCapacityListEps eps caps H limit = (capacityEps eps caps H limit).toList := by
  unfold fastCapacityListEps capacityEps capacityRawEps
  rw [fastPrefixMax_eq]
  change prefixMaxList 0 (dpRevEps eps caps H limit 1 [0]).reverse =
    prefixMaxList 0 (capacityRawAuxEps eps caps H limit limit #[0]).toList
  have h0 : limit - limit + 1 = 1 := by omega
  have hrev := dpRevEps_reverse_eq eps caps H limit limit #[0] le_rfl (by simp)
  simpa [h0] using congrArg (prefixMaxList 0) hrev

/-- Parameterized threshold list of length `M` for height `H`. -/
def threshOfEps (eps : ℕ) (caps : List RiseCap) (M H : ℕ) : List ℕ :=
  let fFwd := fastCapacityListEps eps caps H M
  forceNat (listAt0 fFwd (M / 2)) fun fh =>
    buildThresh fh 0 fFwd.tail.reverse

private lemma threshOfEps_length (eps : ℕ) (caps : List RiseCap) (M H : ℕ) :
    (threshOfEps eps caps M H).length = M := by
  unfold threshOfEps
  simp only [forceNat_eq, buildThresh_length, List.length_reverse, List.length_tail,
    fastCapacityListEps_eq, Array.length_toList, capacityEps_size]
  omega

private lemma threshOfEps_getD (eps : ℕ) (caps : List RiseCap) (M H : ℕ) {idx : ℕ}
    (hidx : idx < M) :
    (threshOfEps eps caps M H).getD idx 0 =
      (capacityEps eps caps H M).getD (M - (idx + 1) + 1) 0 +
        idx * (capacityEps eps caps H M).getD (M / 2) 0 := by
  unfold threshOfEps
  dsimp only
  rw [forceNat_eq]
  set f := capacityEps eps caps H M
  have hfl : fastCapacityListEps eps caps H M = f.toList := fastCapacityListEps_eq eps caps H M
  rw [hfl, listAt0_eq_getD, ← array_getD_eq_toList_getD f (M / 2)]
  have hlen_f : f.toList.length = M + 1 := by
    rw [Array.length_toList, capacityEps_size]
  have hlen_tr : f.toList.tail.reverse.length = M := by
    rw [List.length_reverse, List.length_tail, hlen_f]; omega
  rw [buildThresh_getD _ 0 _ (by rw [hlen_tr]; exact hidx), zero_add]
  congr 1
  rw [array_getD_eq_toList_getD f (M - (idx + 1) + 1)]
  cases hlist : f.toList with
  | nil => rw [hlist] at hlen_f; simp at hlen_f
  | cons x0 xs =>
    rw [hlist, List.length_cons] at hlen_f
    have hxs_len : xs.length = M := by omega
    have hlt_rev : idx < xs.reverse.length := by rw [List.length_reverse, hxs_len]; exact hidx
    have hlt_cons : M - (idx + 1) + 1 < (x0 :: xs).length := by simp [hxs_len]; omega
    simp only [List.tail_cons, List.getD, List.getElem?_eq_getElem hlt_rev,
      List.getElem?_eq_getElem hlt_cons, Option.getD_some, List.getElem_reverse]
    have hpos : M - (idx + 1) + 1 = (M - 1 - idx) + 1 := by omega
    simp only [hpos, List.getElem_cons_succ, hxs_len]

private lemma foldl_updateRanks_eq_eps (eps : ℕ) (caps : List RiseCap) (M a : ℕ) :
    ∀ (gs : List ℕ) (hs : List ℕ), hs.length = M →
      let out := gs.foldl (fun cur H => updateRanks H a (threshOfEps eps caps M H) cur) hs
      out.length = M ∧
        ∀ idx < M, out.getD idx 0 =
          rankHeightAux (hs.getD idx 0)
            (gs.map (fun H => (H, capacityEps eps caps H M))) M a (idx + 1) := by
  intro gs
  induction gs with
  | nil =>
    intro hs hlen
    exact ⟨hlen, fun _ _ => rfl⟩
  | cons H gs ih =>
    intro hs hlen
    have htr_len : (threshOfEps eps caps M H).length = hs.length := by
      rw [threshOfEps_length, hlen]
    have hnext_len : (updateRanks H a (threshOfEps eps caps M H) hs).length = M := by
      rw [updateRanks_length H a _ _ htr_len, hlen]
    obtain ⟨hout_len, hout_get⟩ := ih (updateRanks H a (threshOfEps eps caps M H) hs) hnext_len
    refine ⟨hout_len, fun idx hidx => ?_⟩
    simp only [List.foldl_cons, List.map_cons, rankHeightAux]
    rw [hout_get idx hidx, updateRanks_getD H a _ _ htr_len (by rw [hlen]; exact hidx),
      threshOfEps_getD eps caps M H hidx]
    have hsub : idx + 1 - 1 = idx := by omega
    rw [hsub]
    rfl

private lemma foldl_pairs_eq_eps (eps : ℕ) (caps : List RiseCap) (M : ℕ) :
    ∀ (gs : List ℕ) (pairs : List (FareyRow × List ℕ)),
      gs.foldl (fun ps H =>
        forceNatList (threshOfEps eps caps M H) fun thresh =>
          ps.map (fun p => (p.1, updateRanks H p.1.a thresh p.2))) pairs =
      pairs.map (fun p =>
        (p.1, gs.foldl (fun hs H => updateRanks H p.1.a (threshOfEps eps caps M H) hs) p.2)) := by
  intro gs
  induction gs with
  | nil =>
    intro pairs
    simp
  | cons H gs ih =>
    intro pairs
    rw [List.foldl_cons, forceNatList_eq, ih, List.map_map]
    rfl

/-- Parameterized single-pass evaluation of
`(row, rankUpperNumGen H0 (precomputeBoundsGen eps grid caps M) M row.a)`
for all `row ∈ rows`. -/
def fastRowRankNumsGen (H0 eps : ℕ) (grid : List ℕ) (caps : List RiseCap) (M : ℕ)
    (rows : List FareyRow) : List (FareyRow × ℕ) :=
  let initPairs := rows.map (fun r => (r, List.replicate M H0))
  let finalPairs := grid.foldl (fun pairs H =>
    forceNatList (threshOfEps eps caps M H) fun thresh =>
      pairs.map (fun p => (p.1, updateRanks H p.1.a thresh p.2))) initPairs
  finalPairs.map (fun p => (p.1, (p.2.map (fun h => 2 ^ (220 - h))).sum))

lemma fastRowRankNumsGen_eq (H0 eps : ℕ) (grid : List ℕ) (caps : List RiseCap) (M : ℕ)
    (rows : List FareyRow) :
    fastRowRankNumsGen H0 eps grid caps M rows =
      rows.map (fun r => (r, rankUpperNumGen H0 (precomputeBoundsGen eps grid caps M) M r.a)) := by
  unfold fastRowRankNumsGen
  dsimp only
  rw [foldl_pairs_eq_eps, List.map_map, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  have hrep_len : (List.replicate M H0).length = M := List.length_replicate ..
  obtain ⟨hlen, hget⟩ :=
    foldl_updateRanks_eq_eps eps caps M row.a grid (List.replicate M H0) hrep_len
  let hsFinal :=
    grid.foldl (fun cur H => updateRanks H row.a (threshOfEps eps caps M H) cur)
      (List.replicate M H0)
  change hsFinal.length = M at hlen
  change ∀ idx < M, hsFinal.getD idx 0 =
    rankHeightAux ((List.replicate M H0).getD idx 0)
      (grid.map (fun H => (H, capacityEps eps caps H M))) M row.a (idx + 1) at hget
  unfold rankUpperNumGen
  congr 1
  have hlen_map :
      (hsFinal.map (fun h => 2 ^ (220 - h))).length =
        ((List.range M).map (fun idx =>
          2 ^ (220 - rankHeightGen H0 (precomputeBoundsGen eps grid caps M) M row.a (idx + 1)))).length := by
    rw [List.length_map, List.length_map, List.length_range, hlen]
  refine List.ext_getElem hlen_map fun idx h1 h2 => ?_
  have hidxM : idx < M := by
    simpa [List.length_map, List.length_range] using h2
  have hidxL : idx < hsFinal.length := by
    rw [hlen]; exact hidxM
  have hrep_lt : idx < (List.replicate M H0).length := by
    rw [hrep_len]; exact hidxM
  have hrep_get : (List.replicate M H0).getD idx 0 = H0 := by
    simp [List.getD, List.getElem?_eq_getElem hrep_lt]
  have hgd : hsFinal.getD idx 0 = hsFinal[idx]'hidxL := by
    simp [List.getD, List.getElem?_eq_getElem hidxL]
  have hval : hsFinal[idx]'hidxL =
      rankHeightGen H0 (precomputeBoundsGen eps grid caps M) M row.a (idx + 1) := by
    rw [← hgd, hget idx hidxM, hrep_get]
    rfl
  simp only [List.getElem_map, List.getElem_range]
  change 2 ^ (220 - hsFinal[idx]'hidxL) =
    2 ^ (220 - rankHeightGen H0 (precomputeBoundsGen eps grid caps M) M row.a (idx + 1))
  rw [hval]

end MCycles
end Collatz
