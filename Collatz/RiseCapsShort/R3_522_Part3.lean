import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 3 (`a ∈ (50, 63]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part3

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_4_3 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 39 52 13 = true := by decide +kernel
private theorem cr_522_4_4 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 52 66 13 = true := by decide +kernel
private theorem cr_522_4_5 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 66 80 13 = true := by decide +kernel
private theorem cr_522_4_6 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 80 95 13 = true := by decide +kernel
private theorem cr_522_4_7 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 95 110 13 = true := by decide +kernel
private theorem cr_522_4_8 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 110 126 13 = true := by decide +kernel
private theorem cr_522_4_9 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 126 142 13 = true := by decide +kernel
private theorem cr_522_4_10 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 142 159 13 = true := by decide +kernel
private theorem cr_522_4_11 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 159 177 13 = true := by decide +kernel
private theorem cr_522_4_12 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 177 195 13 = true := by decide +kernel
private theorem cr_522_4_13 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 195 215 13 = true := by decide +kernel
private theorem cr_522_4_14 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 215 236 13 = true := by decide +kernel
private theorem cr_522_4_15 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 236 259 13 = true := by decide +kernel
private theorem cr_522_4_16 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 259 283 13 = true := by decide +kernel
private theorem cr_522_4_17 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 283 311 13 = true := by decide +kernel
private theorem cr_522_4_18 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 311 341 13 = true := by decide +kernel
private theorem cr_522_4_19 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 341 378 13 = true := by decide +kernel
private theorem cr_522_4_20 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 378 426 13 = true := by decide +kernel
private theorem cr_522_4_21 : checkR3Rect16 522 539 5 5 true 5 5 true 50 63 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_4 : ValidBucketRect3 522 539 5 5 true 5 5 true 50 63 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 50 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 50 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 39 ≤ 50 + 1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_3) (checkR3Rect16_sound cr_522_4_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_6) (checkR3Rect16_sound cr_522_4_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_9) (checkR3Rect16_sound cr_522_4_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_11) (checkR3Rect16_sound cr_522_4_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_14) (checkR3Rect16_sound cr_522_4_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_17) (checkR3Rect16_sound cr_522_4_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_4_20) (checkR3Rect16_sound cr_522_4_21))))))

theorem rect_522_part3 : ValidBucketRect3 522 539 5 5 true 5 5 true 50 63 0 539 :=
  vbr_522_row_4

end Collatz.RiseCapsShort.R3_522_Part3
