import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 6 (`a ∈ (136, 169]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part6

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_10_9 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 126 142 13 = true := by decide +kernel
private theorem cr_522_10_10 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 142 159 13 = true := by decide +kernel
private theorem cr_522_10_11 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 159 177 13 = true := by decide +kernel
private theorem cr_522_10_12 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 177 195 13 = true := by decide +kernel
private theorem cr_522_10_13 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 195 215 13 = true := by decide +kernel
private theorem cr_522_10_14 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 215 236 13 = true := by decide +kernel
private theorem cr_522_10_15 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 236 259 13 = true := by decide +kernel
private theorem cr_522_10_16 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 259 283 13 = true := by decide +kernel
private theorem cr_522_10_17 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 283 311 13 = true := by decide +kernel
private theorem cr_522_10_18 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 311 341 13 = true := by decide +kernel
private theorem cr_522_10_19 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 341 378 13 = true := by decide +kernel
private theorem cr_522_10_20 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 378 426 13 = true := by decide +kernel
private theorem cr_522_10_21 : checkR3Rect16 522 539 5 5 true 5 5 true 136 152 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_10 : ValidBucketRect3 522 539 5 5 true 5 5 true 136 152 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 136 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 136 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 136 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 136 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 136 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 80 ≤ 136 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 95 ≤ 136 + 1)) (validBucketRect3_vacuous (by decide : 110 ≤ 136 + 1)))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 126 ≤ 136 + 1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_9) (checkR3Rect16_sound cr_522_10_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_11) (checkR3Rect16_sound cr_522_10_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_14) (checkR3Rect16_sound cr_522_10_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_17) (checkR3Rect16_sound cr_522_10_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_10_20) (checkR3Rect16_sound cr_522_10_21))))))
private theorem cr_522_11_10 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 142 159 13 = true := by decide +kernel
private theorem cr_522_11_11 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 159 177 13 = true := by decide +kernel
private theorem cr_522_11_12 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 177 195 13 = true := by decide +kernel
private theorem cr_522_11_13 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 195 215 13 = true := by decide +kernel
private theorem cr_522_11_14 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 215 236 13 = true := by decide +kernel
private theorem cr_522_11_15 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 236 259 13 = true := by decide +kernel
private theorem cr_522_11_16 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 259 283 13 = true := by decide +kernel
private theorem cr_522_11_17 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 283 311 13 = true := by decide +kernel
private theorem cr_522_11_18 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 311 341 13 = true := by decide +kernel
private theorem cr_522_11_19 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 341 378 13 = true := by decide +kernel
private theorem cr_522_11_20 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 378 426 13 = true := by decide +kernel
private theorem cr_522_11_21 : checkR3Rect16 522 539 5 5 true 5 5 true 152 169 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_11 : ValidBucketRect3 522 539 5 5 true 5 5 true 152 169 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 152 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 152 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 152 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 152 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 152 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 80 ≤ 152 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 95 ≤ 152 + 1)) (validBucketRect3_vacuous (by decide : 110 ≤ 152 + 1)))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 126 ≤ 152 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 142 ≤ 152 + 1)) (checkR3Rect16_sound cr_522_11_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_11) (checkR3Rect16_sound cr_522_11_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_14) (checkR3Rect16_sound cr_522_11_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_17) (checkR3Rect16_sound cr_522_11_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_11_20) (checkR3Rect16_sound cr_522_11_21))))))

theorem rect_522_part6 : ValidBucketRect3 522 539 5 5 true 5 5 true 136 169 0 539 :=
  (validBucketRect3_joinA vbr_522_row_10 vbr_522_row_11)

end Collatz.RiseCapsShort.R3_522_Part6
