import Collatz.WindowCover
import Collatz.WindowCells

/-!
The row A certificate for W27WindowBound. This version uses a single
credit for the 10 pair, without shared charges. It gives a slightly
weaker mean bound than W27, still enough to exclude the putative return.
-/

namespace Collatz.Cycles
open Finset Real

namespace Window.Packed

private lemma cover41 : Cover config cutoff 70648708572 6732832644732 :=
  join cell41 finish (by decide +kernel)

private lemma cover40 : Cover config cutoff 69239985153 13451553349090 :=
  join cell40 cover41 (by decide +kernel)

private lemma cover39 : Cover config cutoff 67831261734 20156371031105 :=
  join cell39 cover40 (by decide +kernel)

private lemma cover38 : Cover config cutoff 65230890664 32485075049417 :=
  join cell38 cover39 (by decide +kernel)

private lemma cover37 : Cover config cutoff 63822167245 39224358413685 :=
  join cell37 cover38 (by decide +kernel)

private lemma cover36 : Cover config cutoff 62413443826 45950955032571 :=
  join cell36 cover37 (by decide +kernel)

private lemma cover35 : Cover config cutoff 59813072756 58335290054246 :=
  join cell35 cover36 (by decide +kernel)

private lemma cover34 : Cover config cutoff 58404349337 65078380965719 :=
  join cell34 cover35 (by decide +kernel)

private lemma cover33 : Cover config cutoff 56995625918 71808621321973 :=
  join cell33 cover34 (by decide +kernel)

private lemma cover32 : Cover config cutoff 55586902499 78524900297168 :=
  join cell32 cover33 (by decide +kernel)

private lemma cover31 : Cover config cutoff 52986531429 90796677421349 :=
  join cell31 cover32 (by decide +kernel)

private lemma cover30 : Cover config cutoff 51577808010 97508800782460 :=
  join cell30 cover31 (by decide +kernel)

private lemma cover29 : Cover config cutoff 50169084591 104209701891915 :=
  join cell29 cover30 (by decide +kernel)

private lemma cover28 : Cover config cutoff 47568713521 116615731190723 :=
  join cell28 cover29 (by decide +kernel)

private lemma cover27 : Cover config cutoff 46159990102 123363030275960 :=
  join cell27 cover28 (by decide +kernel)

private lemma cover26 : Cover config cutoff 44751266683 130099121517307 :=
  join cell26 cover27 (by decide +kernel)

private lemma cover25 : Cover config cutoff 43342543264 136822702450463 :=
  join cell25 cover26 (by decide +kernel)

private lemma cover24 : Cover config cutoff 40742172194 149103862405937 :=
  join cell24 cover25 (by decide +kernel)

private lemma cover23 : Cover config cutoff 39333448775 155709325125344 :=
  join cell23 cover24 (by decide +kernel)

private lemma cover22 : Cover config cutoff 37924725356 162301087441388 :=
  join cell22 cover23 (by decide +kernel)

private lemma cover21 : Cover config cutoff 35324354286 174630873919074 :=
  join cell21 cover22 (by decide +kernel)

private lemma cover20 : Cover config cutoff 33915630867 181262896335616 :=
  join cell20 cover21 (by decide +kernel)

private lemma cover19 : Cover config cutoff 32506907448 187882037963020 :=
  join cell19 cover20 (by decide +kernel)

private lemma cover18 : Cover config cutoff 29906536378 200275395354480 :=
  join cell18 cover19 (by decide +kernel)

private lemma cover17 : Cover config cutoff 28497812959 206902597692857 :=
  join cell17 cover18 (by decide +kernel)

private lemma cover16 : Cover config cutoff 27089089540 213515176882854 :=
  join cell16 cover17 (by decide +kernel)

private lemma cover15 : Cover config cutoff 25680366121 220113461577677 :=
  join cell15 cover16 (by decide +kernel)

private lemma cover14 : Cover config cutoff 23079995051 232409246782716 :=
  join cell14 cover15 (by decide +kernel)

private lemma cover13 : Cover config cutoff 21671271632 239028848091470 :=
  join cell13 cover14 (by decide +kernel)

private lemma cover12 : Cover config cutoff 20262548213 245636052095008 :=
  join cell12 cover13 (by decide +kernel)

private lemma cover11 : Cover config cutoff 17662177143 257995466243049 :=
  join cell11 cover12 (by decide +kernel)

private lemma cover10 : Cover config cutoff 16253453724 264641183432026 :=
  join cell10 cover11 (by decide +kernel)

private lemma cover9 : Cover config cutoff 14844730305 271274221742767 :=
  join cell9 cover10 (by decide +kernel)

private lemma cover8 : Cover config cutoff 13436006886 277893413537790 :=
  join cell8 cover9 (by decide +kernel)

private lemma cover7 : Cover config cutoff 10835635816 289997236132569 :=
  join cell7 cover8 (by decide +kernel)

private lemma cover6 : Cover config cutoff 9426912397 296546129372009 :=
  join cell6 cover7 (by decide +kernel)

private lemma cover5 : Cover config cutoff 8018188978 303083116763075 :=
  join cell5 cover6 (by decide +kernel)

private lemma cover4 : Cover config cutoff 5417817908 315599860569647 :=
  join cell4 cover5 (by decide +kernel)

private lemma cover3 : Cover config cutoff 4009094489 322182372293873 :=
  join cell3 cover4 (by decide +kernel)

private lemma cover2 : Cover config cutoff 2600371070 328753195097418 :=
  join cell2 cover3 (by decide +kernel)

private lemma cover1 : Cover config cutoff 1191647651 335311140492913 :=
  join cell1 cover2 (by decide +kernel)

private lemma cover0 : Cover config cutoff 0 341014549048344 :=
  join cell0 cover1 (by decide +kernel)


lemma no_return {n : ℕ} (hr : T₁^[P] n = n) (hc : oddCount n P = Q)
    (hg : ∀ k, cutoff ≤ T₁^[k] n) : False := by
  apply exclude (need := 323288420338136) (t := 1) cover0
    (by simp [Scheme.inputs,config]) (by unfold Scheme.valid; decide +kernel)
    _ _ hr hg (by decide) (by rfl) (by exact hc)
  · norm_num [cutoff,config,Row.d,Row.den,Q]
    linarith only [log_two_gt]
  · norm_num [cutoff,config,Row.delta,Row.num,Row.den,P,Q,Grid.weight]
    linarith only [log_two_gt,log_three_lt]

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
