import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 1 (`a ∈ (0, 25]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part1

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_0_0 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 0 13 13 = true := by decide +kernel
private theorem cr_522_0_1 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 13 26 13 = true := by decide +kernel
private theorem cr_522_0_2 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 26 39 13 = true := by decide +kernel
private theorem cr_522_0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 39 52 13 = true := by decide +kernel
private theorem cr_522_0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 52 66 13 = true := by decide +kernel
private theorem cr_522_0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 66 80 13 = true := by decide +kernel
private theorem cr_522_0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 80 95 13 = true := by decide +kernel
private theorem cr_522_0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 95 110 13 = true := by decide +kernel
private theorem cr_522_0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 110 126 13 = true := by decide +kernel
private theorem cr_522_0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 126 142 13 = true := by decide +kernel
private theorem cr_522_0_10 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 142 159 13 = true := by decide +kernel
private theorem cr_522_0_11 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 159 177 13 = true := by decide +kernel
private theorem cr_522_0_12 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 177 195 13 = true := by decide +kernel
private theorem cr_522_0_13 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 195 215 13 = true := by decide +kernel
private theorem cr_522_0_14 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 215 236 13 = true := by decide +kernel
private theorem cr_522_0_15 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 236 259 13 = true := by decide +kernel
private theorem cr_522_0_16 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 259 283 13 = true := by decide +kernel
private theorem cr_522_0_17 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 283 311 13 = true := by decide +kernel
private theorem cr_522_0_18 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 311 341 13 = true := by decide +kernel
private theorem cr_522_0_19 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 341 378 13 = true := by decide +kernel
private theorem cr_522_0_20 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 378 426 13 = true := by decide +kernel
private theorem cr_522_0_21 : checkR3Rect16 522 539 5 5 true 5 5 true 0 12 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_0 : ValidBucketRect3 522 539 5 5 true 5 5 true 0 12 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_0) (checkR3Rect16_sound cr_522_0_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_2) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_3) (checkR3Rect16_sound cr_522_0_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_6) (checkR3Rect16_sound cr_522_0_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_9) (checkR3Rect16_sound cr_522_0_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_11) (checkR3Rect16_sound cr_522_0_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_14) (checkR3Rect16_sound cr_522_0_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_17) (checkR3Rect16_sound cr_522_0_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_0_20) (checkR3Rect16_sound cr_522_0_21))))))
private theorem cr_522_1_1 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 13 26 13 = true := by decide +kernel
private theorem cr_522_1_2 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 26 39 13 = true := by decide +kernel
private theorem cr_522_1_3 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 39 52 13 = true := by decide +kernel
private theorem cr_522_1_4 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 52 66 13 = true := by decide +kernel
private theorem cr_522_1_5 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 66 80 13 = true := by decide +kernel
private theorem cr_522_1_6 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 80 95 13 = true := by decide +kernel
private theorem cr_522_1_7 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 95 110 13 = true := by decide +kernel
private theorem cr_522_1_8 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 110 126 13 = true := by decide +kernel
private theorem cr_522_1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 126 142 13 = true := by decide +kernel
private theorem cr_522_1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 142 159 13 = true := by decide +kernel
private theorem cr_522_1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 159 177 13 = true := by decide +kernel
private theorem cr_522_1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 177 195 13 = true := by decide +kernel
private theorem cr_522_1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 195 215 13 = true := by decide +kernel
private theorem cr_522_1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 215 236 13 = true := by decide +kernel
private theorem cr_522_1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 236 259 13 = true := by decide +kernel
private theorem cr_522_1_16 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 259 283 13 = true := by decide +kernel
private theorem cr_522_1_17 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 283 311 13 = true := by decide +kernel
private theorem cr_522_1_18 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 311 341 13 = true := by decide +kernel
private theorem cr_522_1_19 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 341 378 13 = true := by decide +kernel
private theorem cr_522_1_20 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 378 426 13 = true := by decide +kernel
private theorem cr_522_1_21 : checkR3Rect16 522 539 5 5 true 5 5 true 12 25 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_1 : ValidBucketRect3 522 539 5 5 true 5 5 true 12 25 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 12 + 1)) (checkR3Rect16_sound cr_522_1_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_2) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_3) (checkR3Rect16_sound cr_522_1_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_6) (checkR3Rect16_sound cr_522_1_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_9) (checkR3Rect16_sound cr_522_1_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_11) (checkR3Rect16_sound cr_522_1_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_14) (checkR3Rect16_sound cr_522_1_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_17) (checkR3Rect16_sound cr_522_1_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_1_20) (checkR3Rect16_sound cr_522_1_21))))))

theorem rect_522_part1 : ValidBucketRect3 522 539 5 5 true 5 5 true 0 25 0 539 :=
  (validBucketRect3_joinA vbr_522_row_0 vbr_522_row_1)

end Collatz.RiseCapsShort.R3_522_Part1
