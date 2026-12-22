import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 5 (`a ∈ (91, 136]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part5

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_7_6 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 80 95 13 = true := by decide +kernel
private theorem cr_522_7_7 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 95 110 13 = true := by decide +kernel
private theorem cr_522_7_8 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 110 126 13 = true := by decide +kernel
private theorem cr_522_7_9 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 126 142 13 = true := by decide +kernel
private theorem cr_522_7_10 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 142 159 13 = true := by decide +kernel
private theorem cr_522_7_11 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 159 177 13 = true := by decide +kernel
private theorem cr_522_7_12 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 177 195 13 = true := by decide +kernel
private theorem cr_522_7_13 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 195 215 13 = true := by decide +kernel
private theorem cr_522_7_14 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 215 236 13 = true := by decide +kernel
private theorem cr_522_7_15 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 236 259 13 = true := by decide +kernel
private theorem cr_522_7_16 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 259 283 13 = true := by decide +kernel
private theorem cr_522_7_17 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 283 311 13 = true := by decide +kernel
private theorem cr_522_7_18 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 311 341 13 = true := by decide +kernel
private theorem cr_522_7_19 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 341 378 13 = true := by decide +kernel
private theorem cr_522_7_20 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 378 426 13 = true := by decide +kernel
private theorem cr_522_7_21 : checkR3Rect16 522 539 5 5 true 5 5 true 91 105 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_7 : ValidBucketRect3 522 539 5 5 true 5 5 true 91 105 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 91 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 91 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 91 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 91 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 91 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 80 ≤ 91 + 1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_6) (checkR3Rect16_sound cr_522_7_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_9) (checkR3Rect16_sound cr_522_7_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_11) (checkR3Rect16_sound cr_522_7_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_14) (checkR3Rect16_sound cr_522_7_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_17) (checkR3Rect16_sound cr_522_7_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_7_20) (checkR3Rect16_sound cr_522_7_21))))))
private theorem cr_522_8_7 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 95 110 13 = true := by decide +kernel
private theorem cr_522_8_8 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 110 126 13 = true := by decide +kernel
private theorem cr_522_8_9 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 126 142 13 = true := by decide +kernel
private theorem cr_522_8_10 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 142 159 13 = true := by decide +kernel
private theorem cr_522_8_11 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 159 177 13 = true := by decide +kernel
private theorem cr_522_8_12 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 177 195 13 = true := by decide +kernel
private theorem cr_522_8_13 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 195 215 13 = true := by decide +kernel
private theorem cr_522_8_14 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 215 236 13 = true := by decide +kernel
private theorem cr_522_8_15 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 236 259 13 = true := by decide +kernel
private theorem cr_522_8_16 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 259 283 13 = true := by decide +kernel
private theorem cr_522_8_17 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 283 311 13 = true := by decide +kernel
private theorem cr_522_8_18 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 311 341 13 = true := by decide +kernel
private theorem cr_522_8_19 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 341 378 13 = true := by decide +kernel
private theorem cr_522_8_20 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 378 426 13 = true := by decide +kernel
private theorem cr_522_8_21 : checkR3Rect16 522 539 5 5 true 5 5 true 105 120 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_8 : ValidBucketRect3 522 539 5 5 true 5 5 true 105 120 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 105 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 105 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 105 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 105 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 105 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 80 ≤ 105 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 95 ≤ 105 + 1)) (checkR3Rect16_sound cr_522_8_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_9) (checkR3Rect16_sound cr_522_8_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_11) (checkR3Rect16_sound cr_522_8_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_14) (checkR3Rect16_sound cr_522_8_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_17) (checkR3Rect16_sound cr_522_8_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_8_20) (checkR3Rect16_sound cr_522_8_21))))))
private theorem cr_522_9_8 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 110 126 13 = true := by decide +kernel
private theorem cr_522_9_9 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 126 142 13 = true := by decide +kernel
private theorem cr_522_9_10 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 142 159 13 = true := by decide +kernel
private theorem cr_522_9_11 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 159 177 13 = true := by decide +kernel
private theorem cr_522_9_12 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 177 195 13 = true := by decide +kernel
private theorem cr_522_9_13 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 195 215 13 = true := by decide +kernel
private theorem cr_522_9_14 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 215 236 13 = true := by decide +kernel
private theorem cr_522_9_15 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 236 259 13 = true := by decide +kernel
private theorem cr_522_9_16 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 259 283 13 = true := by decide +kernel
private theorem cr_522_9_17 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 283 311 13 = true := by decide +kernel
private theorem cr_522_9_18 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 311 341 13 = true := by decide +kernel
private theorem cr_522_9_19 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 341 378 13 = true := by decide +kernel
private theorem cr_522_9_20 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 378 426 13 = true := by decide +kernel
private theorem cr_522_9_21 : checkR3Rect16 522 539 5 5 true 5 5 true 120 136 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_9 : ValidBucketRect3 522 539 5 5 true 5 5 true 120 136 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 120 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 120 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 120 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 120 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 120 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 80 ≤ 120 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 95 ≤ 120 + 1)) (validBucketRect3_vacuous (by decide : 110 ≤ 120 + 1)))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_9) (checkR3Rect16_sound cr_522_9_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_11) (checkR3Rect16_sound cr_522_9_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_14) (checkR3Rect16_sound cr_522_9_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_17) (checkR3Rect16_sound cr_522_9_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_9_20) (checkR3Rect16_sound cr_522_9_21))))))

theorem rect_522_part5 : ValidBucketRect3 522 539 5 5 true 5 5 true 91 136 0 539 :=
  (validBucketRect3_joinA vbr_522_row_7 (validBucketRect3_joinA vbr_522_row_8 vbr_522_row_9))

end Collatz.RiseCapsShort.R3_522_Part5
