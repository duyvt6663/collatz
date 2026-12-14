import Collatz.WindowCover
import Collatz.WindowWholeCells

/-!
# Cycle bounds charging both ends of a sieved window

The W19 grid and W23 fixed level are as in CyclesSieve. Include the
initial price, as in the cycle-gap draft, and take the complementary
W27 credit on jumps with exponent at least three.
-/
namespace Collatz.Cycles
open Real

namespace Window.Packed.Whole

private lemma coverB44 : Cover (scheme .b) levelB 134839370836 10924775280124 :=
  join cellB44 finish (by decide +kernel)

private lemma coverB43 : Cover (scheme .b) levelB 132150696360 21845807922917 :=
  join cellB43 coverB44 (by decide +kernel)

private lemma coverB42 : Cover (scheme .b) levelB 129462021884 32764553033111 :=
  join cellB42 coverB43 (by decide +kernel)

private lemma coverB41 : Cover (scheme .b) levelB 124498981425 53441255089109 :=
  join cellB41 coverB42 (by decide +kernel)

private lemma coverB40 : Cover (scheme .b) levelB 121810306949 64456326326531 :=
  join cellB40 coverB41 (by decide +kernel)

private lemma coverB39 : Cover (scheme .b) levelB 119121632473 75467572560992 :=
  join cellB39 coverB40 (by decide +kernel)

private lemma coverB38 : Cover (scheme .b) levelB 116432957997 86473947765466 :=
  join cellB38 coverB39 (by decide +kernel)

private lemma coverB37 : Cover (scheme .b) levelB 114158592014 95523493333072 :=
  join cellB37 coverB38 (by decide +kernel)

private lemma coverB36 : Cover (scheme .b) levelB 111469917538 106266267157547 :=
  join cellB36 coverB37 (by decide +kernel)

private lemma coverB35 : Cover (scheme .b) levelB 108781243062 117004411408749 :=
  join cellB35 coverB36 (by decide +kernel)

private lemma coverB34 : Cover (scheme .b) levelB 106092568586 127736324716351 :=
  join cellB34 coverB35 (by decide +kernel)

private lemma coverB33 : Cover (scheme .b) levelB 101129528127 147845984570782 :=
  join cellB33 coverB34 (by decide +kernel)

private lemma coverB32 : Cover (scheme .b) levelB 98440853651 158645233270358 :=
  join cellB32 coverB33 (by decide +kernel)

private lemma coverB31 : Cover (scheme .b) levelB 95752179175 169439519820425 :=
  join cellB31 coverB32 (by decide +kernel)

private lemma coverB30 : Cover (scheme .b) levelB 90789138716 189742505086930 :=
  join cellB30 coverB31 (by decide +kernel)

private lemma coverB29 : Cover (scheme .b) levelB 88100464240 200625772200477 :=
  join cellB29 coverB30 (by decide +kernel)

private lemma coverB28 : Cover (scheme .b) levelB 85411789764 211504765848438 :=
  join cellB28 coverB29 (by decide +kernel)

private lemma coverB27 : Cover (scheme .b) levelB 82723115288 222376236061841 :=
  join cellB27 coverB28 (by decide +kernel)

private lemma coverB26 : Cover (scheme .b) levelB 77760074829 243134224306821 :=
  join cellB26 coverB27 (by decide +kernel)

private lemma coverB25 : Cover (scheme .b) levelB 75071400353 254120531123797 :=
  join cellB25 coverB26 (by decide +kernel)

private lemma coverB24 : Cover (scheme .b) levelB 72382725877 265099020016724 :=
  join cellB24 coverB25 (by decide +kernel)

private lemma coverB23 : Cover (scheme .b) levelB 67419685418 286038249651273 :=
  join cellB23 coverB24 (by decide +kernel)

private lemma coverB22 : Cover (scheme .b) levelB 64731010942 297111115641283 :=
  join cellB22 coverB23 (by decide +kernel)

private lemma coverB21 : Cover (scheme .b) levelB 62042336466 308175588588579 :=
  join cellB21 coverB22 (by decide +kernel)

private lemma coverB20 : Cover (scheme .b) levelB 59353661990 319229599132090 :=
  join cellB20 coverB21 (by decide +kernel)

private lemma coverB19 : Cover (scheme .b) levelB 57079296007 328373696779024 :=
  join cellB19 coverB20 (by decide +kernel)

private lemma coverB18 : Cover (scheme .b) levelB 54390621531 339310223144729 :=
  join cellB18 coverB19 (by decide +kernel)

private lemma coverB17 : Cover (scheme .b) levelB 51701947055 350240932283216 :=
  join cellB17 coverB18 (by decide +kernel)

private lemma coverB16 : Cover (scheme .b) levelB 49013272579 361165301919425 :=
  join cellB16 coverB17 (by decide +kernel)

private lemma coverB15 : Cover (scheme .b) levelB 44050232120 381880517168242 :=
  join cellB15 coverB16 (by decide +kernel)

private lemma coverB14 : Cover (scheme .b) levelB 41361557644 392882398875606 :=
  join cellB14 coverB15 (by decide +kernel)

private lemma coverB13 : Cover (scheme .b) levelB 38672883168 403878144130263 :=
  join cellB13 coverB14 (by decide +kernel)

private lemma coverB12 : Cover (scheme .b) levelB 35984208692 414865108297863 :=
  join cellB12 coverB13 (by decide +kernel)

private lemma coverB11 : Cover (scheme .b) levelB 33709842709 424160142349052 :=
  join cellB11 coverB12 (by decide +kernel)

private lemma coverB10 : Cover (scheme .b) levelB 31021168233 435238038771985 :=
  join cellB10 coverB11 (by decide +kernel)

private lemma coverB9 : Cover (scheme .b) levelB 28332493757 446307097387456 :=
  join cellB9 coverB10 (by decide +kernel)

private lemma coverB8 : Cover (scheme .b) levelB 25643819281 457364337150811 :=
  join cellB8 coverB9 (by decide +kernel)

private lemma coverB7 : Cover (scheme .b) levelB 20680778822 478227040965626 :=
  join cellB7 coverB8 (by decide +kernel)

private lemma coverB6 : Cover (scheme .b) levelB 17992104346 489329641161787 :=
  join cellB6 coverB7 (by decide +kernel)

private lemma coverB5 : Cover (scheme .b) levelB 15303429870 500421577649353 :=
  join cellB5 coverB6 (by decide +kernel)

private lemma coverB4 : Cover (scheme .b) levelB 10340389411 521452475622215 :=
  join cellB4 coverB5 (by decide +kernel)

private lemma coverB3 : Cover (scheme .b) levelB 7651714935 532638421167198 :=
  join cellB3 coverB4 (by decide +kernel)

private lemma coverB2 : Cover (scheme .b) levelB 4963040459 543814082772450 :=
  join cellB2 coverB3 (by decide +kernel)

private lemma coverB1 : Cover (scheme .b) levelB 2274365983 554976701604625 :=
  join cellB1 coverB2 (by decide +kernel)

private lemma coverB0 : Cover (scheme .b) levelB 0 564223587411042 :=
  join cellB0 coverB1 (by decide +kernel)

private lemma coverA41 : Cover (scheme .a) levelA 70648708572 5639845553473 :=
  join cellA41 finish (by decide +kernel)

private lemma coverA40 : Cover (scheme .a) levelA 69239985153 11274051839866 :=
  join cellA40 coverA41 (by decide +kernel)

private lemma coverA39 : Cover (scheme .a) levelA 67831261734 16902161845985 :=
  join cellA39 coverA40 (by decide +kernel)

private lemma coverA38 : Cover (scheme .a) levelA 65230890664 27229257590178 :=
  join cellA38 coverA39 (by decide +kernel)

private lemma coverA37 : Cover (scheme .a) levelA 63822167245 32869445381023 :=
  join cellA37 coverA38 (by decide +kernel)

private lemma coverA36 : Cover (scheme .a) levelA 62413443826 38504049638637 :=
  join cellA36 coverA37 (by decide +kernel)

private lemma coverA35 : Cover (scheme .a) levelA 59813072756 48904541281138 :=
  join cellA35 coverA36 (by decide +kernel)

private lemma coverA34 : Cover (scheme .a) levelA 58404349337 54554045859665 :=
  join cellA34 coverA35 (by decide +kernel)

private lemma coverA33 : Cover (scheme .a) levelA 56995625918 60199524359377 :=
  join cellA33 coverA34 (by decide +kernel)

private lemma coverA32 : Cover (scheme .a) levelA 55586902499 65839134202144 :=
  join cellA32 coverA33 (by decide +kernel)

private lemma coverA31 : Cover (scheme .a) levelA 52986531429 76225424217358 :=
  join cellA31 coverA32 (by decide +kernel)

private lemma coverA30 : Cover (scheme .a) levelA 51577808010 81842012294730 :=
  join cellA30 coverA31 (by decide +kernel)

private lemma coverA29 : Cover (scheme .a) levelA 50169084591 87453756312850 :=
  join cellA29 coverA30 (by decide +kernel)

private lemma coverA28 : Cover (scheme .a) levelA 47568713521 97897689336313 :=
  join cellA28 coverA29 (by decide +kernel)

private lemma coverA27 : Cover (scheme .a) levelA 46159990102 103561456116495 :=
  join cellA27 coverA28 (by decide +kernel)

private lemma coverA26 : Cover (scheme .a) levelA 44751266683 109219908781549 :=
  join cellA26 coverA27 (by decide +kernel)

private lemma coverA25 : Cover (scheme .a) levelA 43342543264 114872531099094 :=
  join cellA25 coverA26 (by decide +kernel)

private lemma coverA24 : Cover (scheme .a) levelA 40742172194 125183225670352 :=
  join cellA24 coverA25 (by decide +kernel)

private lemma coverA23 : Cover (scheme .a) levelA 39333448775 130731592481479 :=
  join cellA23 coverA24 (by decide +kernel)

private lemma coverA22 : Cover (scheme .a) levelA 37924725356 136271316809851 :=
  join cellA22 coverA23 (by decide +kernel)

private lemma coverA21 : Cover (scheme .a) levelA 35324354286 146596357494140 :=
  join cellA21 coverA22 (by decide +kernel)

private lemma coverA20 : Cover (scheme .a) levelA 33915630867 152154401993160 :=
  join cellA20 coverA21 (by decide +kernel)

private lemma coverA19 : Cover (scheme .a) levelA 32506907448 157704540768439 :=
  join cellA19 coverA20 (by decide +kernel)

private lemma coverA18 : Cover (scheme .a) levelA 29906536378 168098732168056 :=
  join cellA18 coverA19 (by decide +kernel)

private lemma coverA17 : Cover (scheme .a) levelA 28497812959 173703064730898 :=
  join cellA17 coverA18 (by decide +kernel)

private lemma coverA16 : Cover (scheme .a) levelA 27089089540 179300036350575 :=
  join cellA16 coverA17 (by decide +kernel)

private lemma coverA15 : Cover (scheme .a) levelA 25680366121 184888934760595 :=
  join cellA15 coverA16 (by decide +kernel)

private lemma coverA14 : Cover (scheme .a) levelA 23079995051 195286599249176 :=
  join cellA14 coverA15 (by decide +kernel)

private lemma coverA13 : Cover (scheme .a) levelA 21671271632 200885615907540 :=
  join cellA13 coverA14 (by decide +kernel)

private lemma coverA12 : Cover (scheme .a) levelA 20262548213 206477128279668 :=
  join cellA12 coverA13 (by decide +kernel)

private lemma coverA11 : Cover (scheme .a) levelA 17662177143 216935911049143 :=
  join cellA11 coverA12 (by decide +kernel)

private lemma coverA10 : Cover (scheme .a) levelA 16253453724 222566051628635 :=
  join cellA10 coverA11 (by decide +kernel)

private lemma coverA9 : Cover (scheme .a) levelA 14844730305 228189576623321 :=
  join cellA9 coverA10 (by decide +kernel)

private lemma coverA8 : Cover (scheme .a) levelA 13436006886 233805230406544 :=
  join cellA8 coverA9 (by decide +kernel)

private lemma coverA7 : Cover (scheme .a) levelA 10835635816 244333782655148 :=
  join cellA7 coverA8 (by decide +kernel)

private lemma coverA6 : Cover (scheme .a) levelA 9426912397 249906388113729 :=
  join cellA6 coverA7 (by decide +kernel)

private lemma coverA5 : Cover (scheme .a) levelA 8018188978 255471429334575 :=
  join cellA5 coverA6 (by decide +kernel)

private lemma coverA4 : Cover (scheme .a) levelA 5417817908 266038995155636 :=
  join cellA4 coverA5 (by decide +kernel)

private lemma coverA3 : Cover (scheme .a) levelA 4009094489 271745434376215 :=
  join cellA3 coverA4 (by decide +kernel)

private lemma coverA2 : Cover (scheme .a) levelA 2600371070 277445360277820 :=
  join cellA2 coverA3 (by decide +kernel)

private lemma coverA1 : Cover (scheme .a) levelA 1191647651 283137342516515 :=
  join cellA1 coverA2 (by decide +kernel)

private lemma coverA0 : Cover (scheme .a) levelA 0 287921951650506 :=
  join cellA0 coverA1 (by decide +kernel)

lemma excludeB (hv : VerifiedBelow levelB) {n L t : ℕ} (hr : T₁^[L] n = n)
    (hg : ∀ k, levelB ≤ T₁^[k] n) (ht : 0 < t) (hl : L = t*217976794617)
    (hc : oddCount n L = t*137528045312) : False := by
  apply exclude (need := 514713490677378) coverB0 (fun _ => ⟨by decide,hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg ht hl hc
  · intro _
    norm_num [levelB,scheme,Row.d,Row.den]
    linarith only [log_two_gt]
  · norm_num [levelB,scheme,Scheme.slots,Scheme.len,Scheme.last,Row.delta,Row.num,Row.den,Grid.weight]
    linarith only [log_two_gt,log_three_lt]

lemma excludeA (hv : VerifiedBelow levelA) {n : ℕ} (hr : T₁^[P] n = n)
    (hg : ∀ k, levelA ≤ T₁^[k] n) (hc : oddCount n P = Q) : False := by
  apply exclude (need := 261981275741130) (t := 1) coverA0 (fun _ => ⟨by decide,hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg (by decide) (by rfl) hc
  · exact fun h => (h rfl).elim
  · norm_num [levelA,scheme,Scheme.slots,Scheme.len,Scheme.last,Row.delta,Row.num,Row.den,P,Q,Grid.weight]
    linarith only [log_two_gt,log_three_lt]

end Window.Packed.Whole

/-- Row B with a new upper-side gap check at the lower reference level. -/
theorem period_ge_of_verified_25529 (hV : VerifiedBelow (25529 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left)
      (by push_cast; linarith only [log_two_gt,log_three_lt])
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · exact (Window.Packed.Whole.excludeB hV hper (cycle_elem_ge_of_verified hV hn hp hper)
      ht hL hKt).elim
  · omega

/-- Row A without the Hercher search. -/
theorem period_ge_of_verified_2159 (hV : VerifiedBelow (2159 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  by_contra! hshort
  obtain ⟨rfl,hK⟩ := Grid.short_A (by decide +kernel) hV hn hp hper hshort
  exact Window.Packed.Whole.excludeA hV hper (cycle_elem_ge_of_verified hV hn hp hper) hK

end Collatz.Cycles
