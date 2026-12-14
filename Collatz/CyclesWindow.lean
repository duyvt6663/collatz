import Collatz.WindowEvaluate
import Collatz.WindowCells
import Collatz.WindowMean

/-!
The row A certificate for W27WindowBound. This version uses a single
credit for the 10 pair, without shared charges. It gives a slightly
weaker mean bound than W27, still enough to exclude the putative return.
-/

namespace Collatz.Cycles
open Finset Real

namespace Window.Packed

private def Cover (z n : ℕ) := ∃ cs, n ≤ config.check cutoff z cs

private lemma finish : Cover Q 0 := ⟨[], Nat.zero_le _⟩

private lemma join {z w t cost rest n : ℕ} (e : short config cutoff z w t = cost)
    (h : Cover w rest)
    (test : (z < w && w ≤ Q && fits z w 42 && t+config.tip ≤ config.top) = true ∧
      width cutoff z w + 1 ≤ 128 * 2^(turns z 41 + 1) ∧
      n ≤ (w-z)*(t+config.tip) - cost + rest) : Cover z n := by
  obtain ⟨cs,hc⟩ := h
  obtain ⟨ok,hs,hn⟩ := test
  have ht := ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hd := short_correct (C := config) hs (by decide) (by decide) t ht.2
  rw [e] at hd
  refine ⟨(w,t)::cs,?_⟩
  rw [Scheme.check, if_pos ok]
  exact hn.trans (Nat.add_le_add (Nat.sub_le_sub_left hd _) hc)

private lemma cover41 : Cover 70648708572 6732832644732 :=
  join cell41 finish (by decide +kernel)

private lemma cover40 : Cover 69239985153 13451553349090 :=
  join cell40 cover41 (by decide +kernel)

private lemma cover39 : Cover 67831261734 20156371031105 :=
  join cell39 cover40 (by decide +kernel)

private lemma cover38 : Cover 65230890664 32485075049417 :=
  join cell38 cover39 (by decide +kernel)

private lemma cover37 : Cover 63822167245 39224358413685 :=
  join cell37 cover38 (by decide +kernel)

private lemma cover36 : Cover 62413443826 45950955032571 :=
  join cell36 cover37 (by decide +kernel)

private lemma cover35 : Cover 59813072756 58335290054246 :=
  join cell35 cover36 (by decide +kernel)

private lemma cover34 : Cover 58404349337 65078380965719 :=
  join cell34 cover35 (by decide +kernel)

private lemma cover33 : Cover 56995625918 71808621321973 :=
  join cell33 cover34 (by decide +kernel)

private lemma cover32 : Cover 55586902499 78524900297168 :=
  join cell32 cover33 (by decide +kernel)

private lemma cover31 : Cover 52986531429 90796677421349 :=
  join cell31 cover32 (by decide +kernel)

private lemma cover30 : Cover 51577808010 97508800782460 :=
  join cell30 cover31 (by decide +kernel)

private lemma cover29 : Cover 50169084591 104209701891915 :=
  join cell29 cover30 (by decide +kernel)

private lemma cover28 : Cover 47568713521 116615731190723 :=
  join cell28 cover29 (by decide +kernel)

private lemma cover27 : Cover 46159990102 123363030275960 :=
  join cell27 cover28 (by decide +kernel)

private lemma cover26 : Cover 44751266683 130099121517307 :=
  join cell26 cover27 (by decide +kernel)

private lemma cover25 : Cover 43342543264 136822702450463 :=
  join cell25 cover26 (by decide +kernel)

private lemma cover24 : Cover 40742172194 149103862405937 :=
  join cell24 cover25 (by decide +kernel)

private lemma cover23 : Cover 39333448775 155709325125344 :=
  join cell23 cover24 (by decide +kernel)

private lemma cover22 : Cover 37924725356 162301087441388 :=
  join cell22 cover23 (by decide +kernel)

private lemma cover21 : Cover 35324354286 174630873919074 :=
  join cell21 cover22 (by decide +kernel)

private lemma cover20 : Cover 33915630867 181262896335616 :=
  join cell20 cover21 (by decide +kernel)

private lemma cover19 : Cover 32506907448 187882037963020 :=
  join cell19 cover20 (by decide +kernel)

private lemma cover18 : Cover 29906536378 200275395354480 :=
  join cell18 cover19 (by decide +kernel)

private lemma cover17 : Cover 28497812959 206902597692857 :=
  join cell17 cover18 (by decide +kernel)

private lemma cover16 : Cover 27089089540 213515176882854 :=
  join cell16 cover17 (by decide +kernel)

private lemma cover15 : Cover 25680366121 220113461577677 :=
  join cell15 cover16 (by decide +kernel)

private lemma cover14 : Cover 23079995051 232409246782716 :=
  join cell14 cover15 (by decide +kernel)

private lemma cover13 : Cover 21671271632 239028848091470 :=
  join cell13 cover14 (by decide +kernel)

private lemma cover12 : Cover 20262548213 245636052095008 :=
  join cell12 cover13 (by decide +kernel)

private lemma cover11 : Cover 17662177143 257995466243049 :=
  join cell11 cover12 (by decide +kernel)

private lemma cover10 : Cover 16253453724 264641183432026 :=
  join cell10 cover11 (by decide +kernel)

private lemma cover9 : Cover 14844730305 271274221742767 :=
  join cell9 cover10 (by decide +kernel)

private lemma cover8 : Cover 13436006886 277893413537790 :=
  join cell8 cover9 (by decide +kernel)

private lemma cover7 : Cover 10835635816 289997236132569 :=
  join cell7 cover8 (by decide +kernel)

private lemma cover6 : Cover 9426912397 296546129372009 :=
  join cell6 cover7 (by decide +kernel)

private lemma cover5 : Cover 8018188978 303083116763075 :=
  join cell5 cover6 (by decide +kernel)

private lemma cover4 : Cover 5417817908 315599860569647 :=
  join cell4 cover5 (by decide +kernel)

private lemma cover3 : Cover 4009094489 322182372293873 :=
  join cell3 cover4 (by decide +kernel)

private lemma cover2 : Cover 2600371070 328753195097418 :=
  join cell2 cover3 (by decide +kernel)

private lemma cover1 : Cover 1191647651 335311140492913 :=
  join cell1 cover2 (by decide +kernel)

private lemma cover0 : Cover 0 341014549048344 :=
  join cell0 cover1 (by decide +kernel)


lemma no_return {n : ℕ} (hr : T₁^[P] n = n) (hc : oddCount n P = Q)
    (hg : ∀ k, cutoff ≤ T₁^[k] n) : False := by
  obtain ⟨cs,hcs⟩ := cover0
  have hv : config.valid := by unfold Scheme.valid; decide +kernel
  have h := mean (need := 323288420338136) config cs (by decide : 0 < cutoff) hv
    (le_trans (by decide +kernel) hcs) hr hc hg
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < cutoff) (hg 0)
  have hl : 3 * (cutoff : ℝ) * corr n P ≤ total cutoff n := by
    rw [corr,total,mul_sum]
    apply sum_le_sum
    intro i _
    split_ifs
    · have hx : (0 : ℝ) < T₁^[i] n := by exact_mod_cast iterate_T₁_pos hn i
      refine le_trans (mul_le_mul_of_nonneg_left
        (log_one_add_inv_three_mul_bounds hx le_rfl).2.le
        (show (0 : ℝ) ≤ 3 * cutoff by norm_num [cutoff])) ?_
      exact le_of_eq (by ring)
    · simp
  rw [← cycle_log_identity hn hr, hc] at hl
  simp only [config,Grid.weight] at h
  push_cast at h hl
  norm_num [cutoff] at h hl
  have gap : (72057431991:ℝ) * (614487 / 1000000) < total cutoff n := by
    norm_num [cutoff]
    have a := log_two_gt
    have b := log_three_lt
    norm_num at a b
    linarith only [hl,a,b]
  norm_num [cutoff] at gap
  linarith only [h, gap]

end Window.Packed

/-- The hypotheses of the row A mean estimate are inconsistent. -/
theorem w27WindowBound : W27WindowBound := by
  intro n hr hc hg
  exact (Window.Packed.no_return hr hc hg).elim

/-- No Hercher search or additional counting assumption. -/
theorem period_ge_of_verified_2323 (hV : VerifiedBelow (2323 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p :=
  period_ge_of_W27 hV w27WindowBound hn hp hper

end Collatz.Cycles
