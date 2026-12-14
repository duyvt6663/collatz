import Collatz.Cycles

/-!
# The phase grid for short cycles

W19 §§1–3, with the grid-only observation in the independent review
`experiments/reviews/review-W19-N61.md`, row 7 (building on N13).
Start at a minimum and use a one-slot shift of the grid. This lets us use natural
remainders even when the total log correction spans more than one slot.
The geometric sum telescopes, so we need neither integration nor window counts.
-/

namespace Collatz.Cycles

open Finset Real

namespace Grid

/-- A cycle may be started at its smallest value before applying the bracket. -/
lemma at_minimum {B n L : ℕ} (hV : VerifiedBelow B) (hn : 2 < n) (hp : 0 < L)
    (hper : T₁^[L] n = n) :
    ∃ m, B ≤ m ∧ T₁^[L] m = m ∧ ∀ k, m ≤ T₁^[k] m := by
  let s := Set.range fun i : ℕ => T₁^[i] n
  obtain ⟨i, hi⟩ := Nat.sInf_mem (s := s) ⟨n, 0, rfl⟩
  change T₁^[i] n = sInf s at hi
  refine ⟨T₁^[i] n, cycle_elem_ge_of_verified hV hn hp hper i, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  · intro k
    rw [← Function.iterate_add_apply, hi]
    exact Nat.sInf_le ⟨k + i, rfl⟩

/-- In each block of q odd inputs the shifted residues visit each slot once. -/
lemma sum_slots {p q : ℕ} (hq : 0 < q) (hc : Nat.Coprime p q) (f : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ range (t * q), f ((i * p + 1) % q) = (t : ℝ) * ∑ j ∈ range q, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    let g := fun i => ((t * q + i) * p + 1) % q
    have hinj : Set.InjOn g ↑(range q) := by
      intro i hi j hj he
      have he' : (t * q + i) * p + 1 ≡ (t * q + j) * p + 1 [MOD q] := he
      have h := Nat.ModEq.cancel_right_of_coprime hc.symm
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he')
      exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
    have him : (range q).image g = range q := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
      · rw [card_image_of_injOn hinj]
    exact (sum_image (f := f) hinj).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) him)

/-- The difference between consecutive exponential weights on the log grid. -/
noncomputable def dropAt (d : ℝ) (j : ℕ) : ℝ :=
  exp (-(j : ℝ) * d) - exp (-((j + 1 : ℕ) : ℝ) * d)

lemma sum_dropAt {q : ℕ} {d : ℝ} (hd : q * d = log 2) :
    ∑ j ∈ range q, dropAt d j = 1 / 2 := by
  unfold dropAt
  rw [sum_range_sub' (fun j : ℕ => exp (-(j : ℝ) * d)), neg_mul (q : ℝ), hd, exp_neg,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma step_le_dropAt (d : ℝ) (j : ℕ) :
    d * exp (-((j + 1 : ℕ) : ℝ) * d) ≤ dropAt d j := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp d)
    (exp_pos (-((j + 1 : ℕ) : ℝ) * d)).le
  rw [← exp_add, show d + -((j + 1 : ℕ) : ℝ) * d = -(j : ℝ) * d by push_cast; ring] at h
  unfold dropAt
  linarith

lemma corr_mono {m : ℕ} (hm : 0 < m) : Monotone (corr m) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [corr_succ]
  apply le_add_of_nonneg_right
  split_ifs
  · have hx : (0 : ℝ) < T₁^[k] m := by exact_mod_cast iterate_T₁_pos hm k
    exact (log_one_add_inv_three_mul_bounds hx le_rfl).1.le
  · exact le_rfl

/-- If the accumulated error is smaller than two grid slots, the shifted
residue is at most one slot above the true log height plus the total error. -/
lemma slot_bound {i k p q : ℕ} {d D x : ℝ} (hd : 0 < d) (hD : D < 2 * d)
    (hx : 0 ≤ x) (hu : x ≤ (i * (p : ℝ) - k * (q : ℝ)) * d + D)
    (hl : (i * (p : ℝ) - k * (q : ℝ)) * d ≤ x + D) :
    (((i * p + 1) % q : ℕ) : ℝ) * d ≤ x + D + d := by
  have hk : k * q ≤ i * p + 1 := by
    by_contra! h
    have h' : (i : ℝ) * p + 1 + 1 ≤ k * (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [mul_le_mul_of_nonneg_right h' hd.le]
  have hr : (i * p + 1) % q + k * q ≤ i * p + 1 := by
    have he : (i * p + 1 - k * q) % q = (i * p + 1) % q := by
      conv => rhs; rw [← Nat.sub_add_cancel hk, Nat.add_mul_mod_self_right]
    have := Nat.mod_le (i * p + 1 - k * q) q
    omega
  have hr' : (((i * p + 1) % q : ℕ) : ℝ) + k * (q : ℝ) ≤ (i : ℝ) * p + 1 := by
    exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right hr' hd.le]

/-- A fixed rational allowance for the log error and the two grid slots. -/
noncomputable def weight : ℝ := 999999999 / 1000000000

lemma charge {m x d D : ℝ} {j : ℕ} (hm : 0 < m) (hx : 0 < x) (hd : 0 < d)
    (hsmall : D + 2 * d ≤ 1 - weight)
    (h : (j : ℝ) * d ≤ log x - log m + D + d) :
    d * weight * (3 * m) * log (1 + 1 / (3 * x)) ≤ dropAt d j := by
  have hw : 0 < weight := by norm_num [weight]
  have he : weight * m ≤ exp (-((j + 1 : ℕ) : ℝ) * d) * x := by
    calc
      _ ≤ exp (-(D + 2 * d)) * m := by
        apply mul_le_mul_of_nonneg_right _ hm.le
        linarith [add_one_le_exp (-(D + 2 * d))]
      _ = exp (-(D + 2 * d) + log m) := by rw [exp_add, exp_log hm]
      _ ≤ exp (-((j + 1 : ℕ) : ℝ) * d + log x) := by
        rw [exp_le_exp]; push_cast; linarith
      _ = _ := by rw [exp_add, exp_log hx]
  calc
    _ ≤ d * weight * (3 * m) * (1 / (3 * x)) :=
      mul_le_mul_of_nonneg_left (log_one_add_inv_three_mul_bounds hx le_rfl).2.le (by positivity)
    _ ≤ d * exp (-((j + 1 : ℕ) : ℝ) * d) := by
      field_simp
      simpa only [neg_mul, mul_neg, mul_comm] using he
    _ ≤ _ := step_le_dropAt d j

/-- Bound every partial correction by the sum over the odd indices already
seen. The even steps advance the shortcut clock but leave this sum unchanged. -/
lemma partial_sum {m L p q : ℕ} {d : ℝ} (hm : 0 < m) (hmin : ∀ k, m ≤ T₁^[k] m)
    (hd : 0 < d) (hdq : q * d = log 2) (he : 0 ≤ p * d - log 3)
    (htot : corr m L = oddCount m L * (p * d - log 3))
    (hD : corr m L < 2 * d) (hsmall : corr m L + 2 * d ≤ 1 - weight)
    (k : ℕ) (hk : k ≤ L) :
    d * weight * (3 * m) * corr m k ≤
      ∑ i ∈ range (oddCount m k), dropAt d ((i * p + 1) % q) := by
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    specialize ih hk'
    rw [corr_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[k] m) with h | h
    · simp only [h, Nat.zero_ne_one, if_false, add_zero]; exact ih
    rw [h, if_pos rfl, sum_range_succ, mul_add]
    apply add_le_add ih
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hx : (m : ℝ) ≤ T₁^[k] m := by exact_mod_cast hmin k
    apply charge hm' (hm'.trans_le hx) hd hsmall
    have hle : oddCount m k ≤ oddCount m L :=
      sum_le_sum_of_subset (range_mono hk')
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle) he
    rw [← htot] at h1
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (oddCount m k)) he
    have h3 : 0 ≤ corr m k := by simpa [corr] using corr_mono hm (Nat.zero_le k)
    have h4 := corr_mono hm hk'
    have h5 := log_iterate_T₁ hm k
    rw [← hdq] at h5
    apply slot_bound (k := k) hd hD (sub_nonneg.mpr (log_le_log hm' hx))
    · linarith only [h5, h2, h4]
    · linarith only [h5, h1, h3]

/-- The grid excludes the whole branch (L,K) = t(p,q) when the lower
bound B makes the required correction exceed the grid sum. -/
lemma exclude {m B L p q t : ℕ} (hB : 0 < B) (hm : B ≤ m) (hmin : ∀ k, m ≤ T₁^[k] m)
    (hper : T₁^[L] m = m) (ht : 0 < t) (hL : L = t * p) (hK : oddCount m L = t * q)
    (hq : 0 < q) (hc : Nat.Coprime p q)
    (hpos : 0 < p * log 2 - q * log 3)
    (hD : t * (p * log 2 - q * log 3) * q < 2 * log 2)
    (hsmall : t * (p * log 2 - q * log 3) * q + 2 * log 2 ≤ (1 - weight) * q)
    (hlarge : (q : ℝ) / 2 < (69314718 / 100000000) * weight * (3 * B) * (p * log 2 - q * log 3)) : False := by
  have hm0 := hB.trans_le hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let d := log 2 / q
  have hd : 0 < d := div_pos (log_pos (by norm_num)) hq'
  have hdq : q * d = log 2 := mul_div_cancel₀ _ hq'.ne'
  have hcorr : corr m L = t * (p * log 2 - q * log 3) := by
    rw [← cycle_log_identity hm0 hper, hK, hL]
    push_cast
    ring
  have heq : (q : ℝ) * (p * d - log 3) = p * log 2 - q * log 3 := by
    rw [← hdq]; ring
  have he : 0 ≤ p * d - log 3 := nonneg_of_mul_nonneg_right (heq.symm ▸ hpos.le) hq'
  have htot : corr m L = oddCount m L * (p * d - log 3) := by
    rw [hcorr, hK, Nat.cast_mul, mul_assoc, heq]
  have hD' : corr m L < 2 * d := by
    apply lt_of_mul_lt_mul_right _ hq'.le
    rw [hcorr, mul_assoc 2, mul_comm d, hdq]
    exact hD
  have hsmall' : corr m L + 2 * d ≤ 1 - weight := by
    apply le_of_mul_le_mul_right _ hq'
    rw [hcorr, add_mul, mul_assoc 2, mul_comm d, hdq]
    exact hsmall
  have hsum := partial_sum hm0 hmin hd hdq he htot hD' hsmall' L le_rfl
  rw [hK, sum_slots hq hc, sum_dropAt hdq, hcorr] at hsum
  have hw : 0 < weight := by norm_num [weight]
  have hbound : (q : ℝ) / 2 < log 2 * weight * (3 * m) * (p * log 2 - q * log 3) := by
    have hBm : (B : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : (69314718 / 100000000 : ℝ) ≤ log 2 := by linarith only [log_two_gt]
    exact hlarge.trans_le (by gcongr)
  rw [← hdq] at hbound
  have hfin := mul_le_mul_of_nonneg_left hsum hq'.le
  rw [← hdq] at hfin
  linarith only [hfin, mul_lt_mul_of_pos_left hbound ht']

/-- In row A the near branch contains just one possible pair, since b < q. -/
lemma short_A {B n L : ℕ} (hB : 2 ^ 71 ≤ B) (hV : VerifiedBelow B) (hn : 2 < n)
    (hp : 0 < L) (hper : T₁^[L] n = n) (hl : L < 217976794617) :
    L = 114208327604 ∧ oddCount n L = 72057431991 := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) (verifiedBelow_mono hB hV) hn hp hper
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, hKlt⟩ | ⟨_, hLge⟩
  · constructor <;> omega
  · omega

end Grid

/-- W19, row A, using only the grid. No counting hypothesis or Hercher search. -/
theorem period_ge_of_verified_2727 (hV : VerifiedBelow (2727 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  by_contra! hshort
  obtain ⟨m, hm, hret, hmin⟩ := Grid.at_minimum hV hn hp hper
  obtain ⟨hL, hK⟩ := Grid.short_A (by decide +kernel) hV (by omega) hp hret hshort
  apply Grid.exclude (p := 114208327604) (q := 72057431991) (t := 1)
    (by decide +kernel) hm hmin hret (by decide) (by omega) (by omega) (by decide)
    (by decide +kernel)
  all_goals
    simp only [Grid.weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith only [log_two_gt, log_two_lt, log_three_gt, log_three_lt]

/-- W19, row B. The shift also handles a cycle containing up to six grid blocks. -/
theorem period_ge_of_verified_31917 (hV : VerifiedBelow (31917 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p := by
  obtain ⟨m, hm, hret, hmin⟩ := Grid.at_minimum hV hn hp hper
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (X₀ := 28955 * 2 ^ 60) (by norm_num)
    (verifiedBelow_mono (by decide +kernel) hV) (by omega) hp hret
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left) (by exact_mod_cast certC_gap)
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, hKlt⟩ | ⟨_, hLge⟩
  · exfalso
    have ht6 : (t : ℝ) ≤ 6 := by exact_mod_cast (show t ≤ 6 by omega)
    have hδ : 0 < 217976794617 * log 2 - 137528045312 * log 3 := by
      linarith only [log_two_gt, log_three_lt]
    have hmax := mul_le_mul_of_nonneg_right ht6 hδ.le
    apply Grid.exclude (by decide +kernel) hm hmin hret ht hL hKt (by decide) (by decide +kernel)
    all_goals
      simp only [Grid.weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hmax, log_two_gt, log_two_lt, log_three_gt, log_three_lt]
  · omega

/-- The reciprocal-mean consequence of W27's row A count, rounded up.
For D = 2323·2^60 the mean of D/x over the q odd points is at most 0.6143.
This is an explicit hypothesis. The pair-credit count is outside this file. -/
def W27WindowBound : Prop :=
  ∀ n : ℕ, T₁^[114208327604] n = n → oddCount n 114208327604 = 72057431991 →
    (∀ i, 2323 * 2 ^ 60 ≤ T₁^[i] n) →
    (∑ i ∈ range 114208327604, if T₁^[i] n % 2 = 1 then
      (2323 * 2 ^ 60 : ℝ) / (T₁^[i] n : ℝ) else 0) ≤ 72057431991 * (6143 / 10000)

/-- W27, row A, conditional on its counting estimate. -/
theorem period_ge_of_W27 (hV : VerifiedBelow (2323 * 2 ^ 60)) (hW : W27WindowBound)
    {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  by_contra! hshort
  obtain ⟨rfl, hK⟩ := Grid.short_A (by decide +kernel) hV hn hp hper hshort
  have hmean := hW n hper hK (cycle_elem_ge_of_verified hV hn hp hper)
  have hbound : 3 * (2323 * 2 ^ 60 : ℝ) * corr n 114208327604 ≤
      72057431991 * (6143 / 10000) := by
    rw [corr, mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) hmean
    split_ifs
    · have hx : (0 : ℝ) < T₁^[i] n := by exact_mod_cast iterate_T₁_pos (by omega) i
      refine le_trans (mul_le_mul_of_nonneg_left
        (log_one_add_inv_three_mul_bounds hx le_rfl).2.le (by positivity)) ?_
      exact le_of_eq (by ring)
    · simp
  rw [← cycle_log_identity (by omega) hper, hK] at hbound
  push_cast at hbound
  linarith only [hbound, log_two_gt, log_three_lt]

end Collatz.Cycles
