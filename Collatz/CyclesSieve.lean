import Collatz.WindowCover
import Collatz.WindowSieveCells

/-!
# Cycle bounds using verified predecessors

Use W19's grid, W23's fixed reference and a W27 pair credit. The
additional restriction in WindowSieve uses verification for trajectories
joining a cycle. This replaces the 49-transition residue matching of
experiments/friends/cycle-gap/DRAFT.md with a 41-transition count.
-/
namespace Collatz.Cycles
open Real

namespace Window.Packed

private lemma coverB41 : Cover (filtered .b) levelB 134839370836 3850123920245 :=
  join cellB41 finish (by decide +kernel)

private lemma coverB40 : Cover (filtered .b) levelB 132150696360 7702841003404 :=
  join cellB40 coverB41 (by decide +kernel)

private lemma coverB39 : Cover (filtered .b) levelB 129462021884 11552046917036 :=
  join cellB39 coverB40 (by decide +kernel)

private lemma coverB38 : Cover (filtered .b) levelB 124498981425 18612045259656 :=
  join cellB38 coverB39 (by decide +kernel)

private lemma coverB37 : Cover (filtered .b) levelB 121810306949 22473772801012 :=
  join cellB37 coverB38 (by decide +kernel)

private lemma coverB36 : Cover (filtered .b) levelB 119121632473 26335389248054 :=
  join cellB36 coverB37 (by decide +kernel)

private lemma coverB35 : Cover (filtered .b) levelB 114158592014 33492420620732 :=
  join cellB35 coverB36 (by decide +kernel)

private lemma coverB34 : Cover (filtered .b) levelB 111469917538 37385772338460 :=
  join cellB34 coverB35 (by decide +kernel)

private lemma coverB33 : Cover (filtered .b) levelB 108781243062 41278457259922 :=
  join cellB33 coverB34 (by decide +kernel)

private lemma coverB32 : Cover (filtered .b) levelB 106092568586 45168236253877 :=
  join cellB32 coverB33 (by decide +kernel)

private lemma coverB31 : Cover (filtered .b) levelB 101129528127 52217556888846 :=
  join cellB31 coverB32 (by decide +kernel)

private lemma coverB30 : Cover (filtered .b) levelB 98440853651 56071056178720 :=
  join cellB30 coverB31 (by decide +kernel)

private lemma coverB29 : Cover (filtered .b) levelB 95752179175 59923425083232 :=
  join cellB29 coverB30 (by decide +kernel)

private lemma coverB28 : Cover (filtered .b) levelB 90789138716 67043827266084 :=
  join cellB28 coverB29 (by decide +kernel)

private lemma coverB27 : Cover (filtered .b) levelB 88100464240 70955756618640 :=
  join cellB27 coverB28 (by decide +kernel)

private lemma coverB26 : Cover (filtered .b) levelB 85411789764 74868714385627 :=
  join cellB26 coverB27 (by decide +kernel)

private lemma coverB25 : Cover (filtered .b) levelB 82723115288 78778965709211 :=
  join cellB25 coverB26 (by decide +kernel)

private lemma coverB24 : Cover (filtered .b) levelB 77760074829 85719940035691 :=
  join cellB24 coverB25 (by decide +kernel)

private lemma coverB23 : Cover (filtered .b) levelB 75071400353 89524355730625 :=
  join cellB23 coverB24 (by decide +kernel)

private lemma coverB22 : Cover (filtered .b) levelB 72382725877 93325238891820 :=
  join cellB22 coverB23 (by decide +kernel)

private lemma coverB21 : Cover (filtered .b) levelB 67419685418 100323012048413 :=
  join cellB21 coverB22 (by decide +kernel)

private lemma coverB20 : Cover (filtered .b) levelB 64731010942 104148115695494 :=
  join cellB20 coverB21 (by decide +kernel)

private lemma coverB19 : Cover (filtered .b) levelB 62042336466 107976412082452 :=
  join cellB19 coverB20 (by decide +kernel)

private lemma coverB18 : Cover (filtered .b) levelB 57079296007 115066181456062 :=
  join cellB18 coverB19 (by decide +kernel)

private lemma coverB17 : Cover (filtered .b) levelB 54390621531 118959048240224 :=
  join cellB17 coverB18 (by decide +kernel)

private lemma coverB16 : Cover (filtered .b) levelB 51701947055 122848444572727 :=
  join cellB16 coverB17 (by decide +kernel)

private lemma coverB15 : Cover (filtered .b) levelB 49013272579 126735163797549 :=
  join cellB15 coverB16 (by decide +kernel)

private lemma coverB14 : Cover (filtered .b) levelB 44050232120 133813200597109 :=
  join cellB14 coverB15 (by decide +kernel)

private lemma coverB13 : Cover (filtered .b) levelB 41361557644 137695727623808 :=
  join cellB13 coverB14 (by decide +kernel)

private lemma coverB12 : Cover (filtered .b) levelB 38672883168 141579264937256 :=
  join cellB12 coverB13 (by decide +kernel)

private lemma coverB11 : Cover (filtered .b) levelB 33709842709 148758271461660 :=
  join cellB11 coverB12 (by decide +kernel)

private lemma coverB10 : Cover (filtered .b) levelB 31021168233 152672768379756 :=
  join cellB10 coverB11 (by decide +kernel)

private lemma coverB9 : Cover (filtered .b) levelB 28332493757 156600441486940 :=
  join cellB9 coverB10 (by decide +kernel)

private lemma coverB8 : Cover (filtered .b) levelB 25643819281 160525958274842 :=
  join cellB8 coverB9 (by decide +kernel)

private lemma coverB7 : Cover (filtered .b) levelB 20680778822 167539341055086 :=
  join cellB7 coverB8 (by decide +kernel)

private lemma coverB6 : Cover (filtered .b) levelB 17992104346 171375235534709 :=
  join cellB6 coverB7 (by decide +kernel)

private lemma coverB5 : Cover (filtered .b) levelB 15303429870 175211141671697 :=
  join cellB5 coverB6 (by decide +kernel)

private lemma coverB4 : Cover (filtered .b) levelB 10340389411 182282505180696 :=
  join cellB4 coverB5 (by decide +kernel)

private lemma coverB3 : Cover (filtered .b) levelB 7651714935 186171964504266 :=
  join cellB3 coverB4 (by decide +kernel)

private lemma coverB2 : Cover (filtered .b) levelB 4963040459 190062893673066 :=
  join cellB2 coverB3 (by decide +kernel)

private lemma coverB1 : Cover (filtered .b) levelB 2274365983 193952237199660 :=
  join cellB1 coverB2 (by decide +kernel)

private lemma coverB0 : Cover (filtered .b) levelB 0 197213953110607 :=
  join cellB0 coverB1 (by decide +kernel)

private lemma coverA41 : Cover (filtered .a) levelA 70648708572 2259745297614 :=
  join cellA41 finish (by decide +kernel)

private lemma coverA40 : Cover (filtered .a) levelA 69239985153 4516813836258 :=
  join cellA40 coverA41 (by decide +kernel)

private lemma coverA39 : Cover (filtered .a) levelA 67831261734 6771288384759 :=
  join cellA39 coverA40 (by decide +kernel)

private lemma coverA38 : Cover (filtered .a) levelA 65230890664 10908346687550 :=
  join cellA38 coverA39 (by decide +kernel)

private lemma coverA37 : Cover (filtered .a) levelA 63822167245 13168453182956 :=
  join cellA37 coverA38 (by decide +kernel)

private lemma coverA36 : Cover (filtered .a) levelA 62413443826 15427581150065 :=
  join cellA36 coverA37 (by decide +kernel)

private lemma coverA35 : Cover (filtered .a) levelA 59813072756 19597260549152 :=
  join cellA35 coverA36 (by decide +kernel)

private lemma coverA34 : Cover (filtered .a) levelA 58404349337 21859264456179 :=
  join cellA34 coverA35 (by decide +kernel)

private lemma coverA33 : Cover (filtered .a) levelA 56995625918 24119477585052 :=
  join cellA33 coverA34 (by decide +kernel)

private lemma coverA32 : Cover (filtered .a) levelA 55586902499 26377396387412 :=
  join cellA32 coverA33 (by decide +kernel)

private lemma coverA31 : Cover (filtered .a) levelA 52986531429 30520710351416 :=
  join cellA31 coverA32 (by decide +kernel)

private lemma coverA30 : Cover (filtered .a) levelA 51577808010 32760299607165 :=
  join cellA30 coverA31 (by decide +kernel)

private lemma coverA29 : Cover (filtered .a) levelA 50169084591 34998186716382 :=
  join cellA29 coverA30 (by decide +kernel)

private lemma coverA28 : Cover (filtered .a) levelA 47568713521 39167647636961 :=
  join cellA28 coverA29 (by decide +kernel)

private lemma coverA27 : Cover (filtered .a) levelA 46159990102 41430502683163 :=
  join cellA27 coverA28 (by decide +kernel)

private lemma coverA26 : Cover (filtered .a) levelA 44751266683 43692493859347 :=
  join cellA26 coverA27 (by decide +kernel)

private lemma coverA25 : Cover (filtered .a) levelA 43342543264 45951426835138 :=
  join cellA25 coverA26 (by decide +kernel)

private lemma coverA24 : Cover (filtered .a) levelA 40742172194 50062851960851 :=
  join cellA24 coverA25 (by decide +kernel)

private lemma coverA23 : Cover (filtered .a) levelA 39333448775 52275879520064 :=
  join cellA23 coverA24 (by decide +kernel)

private lemma coverA22 : Cover (filtered .a) levelA 37924725356 54485517833652 :=
  join cellA22 coverA23 (by decide +kernel)

private lemma coverA21 : Cover (filtered .a) levelA 35324354286 58607186604668 :=
  join cellA21 coverA22 (by decide +kernel)

private lemma coverA20 : Cover (filtered .a) levelA 33915630867 60825762489153 :=
  join cellA20 coverA21 (by decide +kernel)

private lemma coverA19 : Cover (filtered .a) levelA 32506907448 63042463111968 :=
  join cellA19 coverA20 (by decide +kernel)

private lemma coverA18 : Cover (filtered .a) levelA 29906536378 67196600250554 :=
  join cellA18 coverA19 (by decide +kernel)

private lemma coverA17 : Cover (filtered .a) levelA 28497812959 69434973396704 :=
  join cellA17 coverA18 (by decide +kernel)

private lemma coverA16 : Cover (filtered .a) levelA 27089089540 71669855659931 :=
  join cellA16 coverA17 (by decide +kernel)

private lemma coverA15 : Cover (filtered .a) levelA 25680366121 73901613676769 :=
  join cellA15 coverA16 (by decide +kernel)

private lemma coverA14 : Cover (filtered .a) levelA 23079995051 78044950510720 :=
  join cellA14 coverA15 (by decide +kernel)

private lemma coverA13 : Cover (filtered .a) levelA 21671271632 80275343455711 :=
  join cellA13 coverA14 (by decide +kernel)

private lemma coverA12 : Cover (filtered .a) levelA 20262548213 82504040069677 :=
  join cellA12 coverA13 (by decide +kernel)

private lemma coverA11 : Cover (filtered .a) levelA 17662177143 86675775624204 :=
  join cellA11 coverA12 (by decide +kernel)

private lemma coverA10 : Cover (filtered .a) levelA 16253453724 88916536417100 :=
  join cellA10 coverA11 (by decide +kernel)

private lemma coverA9 : Cover (filtered .a) levelA 14844730305 91155165656148 :=
  join cellA9 coverA10 (by decide +kernel)

private lemma coverA8 : Cover (filtered .a) levelA 13436006886 93390974663545 :=
  join cellA8 coverA9 (by decide +kernel)

private lemma coverA7 : Cover (filtered .a) levelA 10835635816 97550591883206 :=
  join cellA7 coverA8 (by decide +kernel)

private lemma coverA6 : Cover (filtered .a) levelA 9426912397 99756371690117 :=
  join cellA6 coverA7 (by decide +kernel)

private lemma coverA5 : Cover (filtered .a) levelA 8018188978 101959711318618 :=
  join cellA5 coverA6 (by decide +kernel)

private lemma coverA4 : Cover (filtered .a) levelA 5417817908 106141096377979 :=
  join cellA4 coverA5 (by decide +kernel)

private lemma coverA3 : Cover (filtered .a) levelA 4009094489 108402335892488 :=
  join cellA3 coverA4 (by decide +kernel)

private lemma coverA2 : Cover (filtered .a) levelA 2600371070 110662388119356 :=
  join cellA2 coverA3 (by decide +kernel)

private lemma coverA1 : Cover (filtered .a) levelA 1191647651 112918879940811 :=
  join cellA1 coverA2 (by decide +kernel)

private lemma coverA0 : Cover (filtered .a) levelA 0 114815271278974 :=
  join cellA0 coverA1 (by decide +kernel)

lemma excludeB (hv : VerifiedBelow levelB) {n L t : ℕ} (hr : T₁^[L] n = n)
    (hg : ∀ k, levelB ≤ T₁^[k] n) (ht : 0 < t) (hl : L = t*217976794617)
    (hc : oddCount n L = t*137528045312) : False := by
  apply exclude (need := 188412158061071) coverB0 (fun _ => ⟨by decide,hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg ht hl hc
  · intro _
    norm_num [levelB,filtered,Row.d,Row.den]
    linarith only [log_two_gt]
  · norm_num [levelB,filtered,Scheme.slots,Scheme.len,Scheme.last,Row.delta,Row.num,Row.den,Grid.weight]
    linarith only [log_two_gt,log_three_lt]

lemma excludeA (hv : VerifiedBelow levelA) {n : ℕ} (hr : T₁^[P] n = n)
    (hg : ∀ k, levelA ≤ T₁^[k] n) (hc : oddCount n P = Q) : False := by
  apply exclude (need := 110203595481982) (t := 1) coverA0 (fun _ => ⟨by decide,hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg (by decide) (by rfl) hc
  · exact fun h => (h rfl).elim
  · norm_num [levelA,filtered,Scheme.slots,Scheme.len,Scheme.last,Row.delta,Row.num,Row.den,P,Q,Grid.weight]
    linarith only [log_two_gt,log_three_lt]

end Window.Packed

/-- Row B with a new upper-side gap check at the lower reference level. -/
theorem period_ge_of_verified_26142 (hV : VerifiedBelow (26142 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left)
      (by push_cast; linarith only [log_two_gt,log_three_lt])
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · exact (Window.Packed.excludeB hV hper (cycle_elem_ge_of_verified hV hn hp hper)
      ht hL hKt).elim
  · omega

theorem period_ge_of_verified_26320 (hV : VerifiedBelow (26320 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p :=
  period_ge_of_verified_26142 (verifiedBelow_mono (by decide +kernel) hV) hn hp hper

/-- Row A without the Hercher search. -/
theorem period_ge_of_verified_2177 (hV : VerifiedBelow (2177 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  by_contra! hshort
  obtain ⟨rfl,hK⟩ := Grid.short_A (by decide +kernel) hV hn hp hper hshort
  exact Window.Packed.excludeA hV hper (cycle_elem_ge_of_verified hV hn hp hper) hK

theorem period_ge_of_verified_2187 (hV : VerifiedBelow (2187 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p :=
  period_ge_of_verified_2177 (verifiedBelow_mono (by decide +kernel) hV) hn hp hper

end Collatz.Cycles
