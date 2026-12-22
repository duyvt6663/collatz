import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 4 (`a ∈ (63, 91]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part4

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_5_4 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 52 66 13 = true := by decide +kernel
private theorem cr_522_5_5 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 66 80 13 = true := by decide +kernel
private theorem cr_522_5_6 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 80 95 13 = true := by decide +kernel
private theorem cr_522_5_7 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 95 110 13 = true := by decide +kernel
private theorem cr_522_5_8 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 110 126 13 = true := by decide +kernel
private theorem cr_522_5_9 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 126 142 13 = true := by decide +kernel
private theorem cr_522_5_10 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 142 159 13 = true := by decide +kernel
private theorem cr_522_5_11 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 159 177 13 = true := by decide +kernel
private theorem cr_522_5_12 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 177 195 13 = true := by decide +kernel
private theorem cr_522_5_13 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 195 215 13 = true := by decide +kernel
private theorem cr_522_5_14 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 215 236 13 = true := by decide +kernel
private theorem cr_522_5_15 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 236 259 13 = true := by decide +kernel
private theorem cr_522_5_16 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 259 283 13 = true := by decide +kernel
private theorem cr_522_5_17 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 283 311 13 = true := by decide +kernel
private theorem cr_522_5_18 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 311 341 13 = true := by decide +kernel
private theorem cr_522_5_19 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 341 378 13 = true := by decide +kernel
private theorem cr_522_5_20 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 378 426 13 = true := by decide +kernel
private theorem cr_522_5_21 : checkR3Rect16 522 539 5 5 true 5 5 true 63 77 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_5 : ValidBucketRect3 522 539 5 5 true 5 5 true 63 77 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 63 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 63 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 63 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 63 + 1)) (checkR3Rect16_sound cr_522_5_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_6) (checkR3Rect16_sound cr_522_5_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_9) (checkR3Rect16_sound cr_522_5_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_11) (checkR3Rect16_sound cr_522_5_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_14) (checkR3Rect16_sound cr_522_5_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_17) (checkR3Rect16_sound cr_522_5_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_5_20) (checkR3Rect16_sound cr_522_5_21))))))
private theorem cr_522_6_5 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 66 80 13 = true := by decide +kernel
private theorem cr_522_6_6 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 80 95 13 = true := by decide +kernel
private theorem cr_522_6_7 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 95 110 13 = true := by decide +kernel
private theorem cr_522_6_8 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 110 126 13 = true := by decide +kernel
private theorem cr_522_6_9 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 126 142 13 = true := by decide +kernel
private theorem cr_522_6_10 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 142 159 13 = true := by decide +kernel
private theorem cr_522_6_11 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 159 177 13 = true := by decide +kernel
private theorem cr_522_6_12 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 177 195 13 = true := by decide +kernel
private theorem cr_522_6_13 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 195 215 13 = true := by decide +kernel
private theorem cr_522_6_14 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 215 236 13 = true := by decide +kernel
private theorem cr_522_6_15 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 236 259 13 = true := by decide +kernel
private theorem cr_522_6_16 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 259 283 13 = true := by decide +kernel
private theorem cr_522_6_17 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 283 311 13 = true := by decide +kernel
private theorem cr_522_6_18 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 311 341 13 = true := by decide +kernel
private theorem cr_522_6_19 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 341 378 13 = true := by decide +kernel
private theorem cr_522_6_20 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 378 426 13 = true := by decide +kernel
private theorem cr_522_6_21 : checkR3Rect16 522 539 5 5 true 5 5 true 77 91 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_6 : ValidBucketRect3 522 539 5 5 true 5 5 true 77 91 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 77 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 77 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 77 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 52 ≤ 77 + 1)) (validBucketRect3_vacuous (by decide : 66 ≤ 77 + 1))))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_6) (checkR3Rect16_sound cr_522_6_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_9) (checkR3Rect16_sound cr_522_6_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_11) (checkR3Rect16_sound cr_522_6_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_14) (checkR3Rect16_sound cr_522_6_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_17) (checkR3Rect16_sound cr_522_6_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_6_20) (checkR3Rect16_sound cr_522_6_21))))))

theorem rect_522_part4 : ValidBucketRect3 522 539 5 5 true 5 5 true 63 91 0 539 :=
  (validBucketRect3_joinA vbr_522_row_5 vbr_522_row_6)

end Collatz.RiseCapsShort.R3_522_Part4
