import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 522, 539)` Bucket `11` Part 2 (`a ∈ (25, 50]`)
-/

namespace Collatz.RiseCapsShort.R3_522_Part2

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_522_2_2 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 26 39 13 = true := by decide +kernel
private theorem cr_522_2_3 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 39 52 13 = true := by decide +kernel
private theorem cr_522_2_4 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 52 66 13 = true := by decide +kernel
private theorem cr_522_2_5 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 66 80 13 = true := by decide +kernel
private theorem cr_522_2_6 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 80 95 13 = true := by decide +kernel
private theorem cr_522_2_7 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 95 110 13 = true := by decide +kernel
private theorem cr_522_2_8 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 110 126 13 = true := by decide +kernel
private theorem cr_522_2_9 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 126 142 13 = true := by decide +kernel
private theorem cr_522_2_10 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 142 159 13 = true := by decide +kernel
private theorem cr_522_2_11 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 159 177 13 = true := by decide +kernel
private theorem cr_522_2_12 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 177 195 13 = true := by decide +kernel
private theorem cr_522_2_13 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 195 215 13 = true := by decide +kernel
private theorem cr_522_2_14 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 215 236 13 = true := by decide +kernel
private theorem cr_522_2_15 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 236 259 13 = true := by decide +kernel
private theorem cr_522_2_16 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 259 283 13 = true := by decide +kernel
private theorem cr_522_2_17 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 283 311 13 = true := by decide +kernel
private theorem cr_522_2_18 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 311 341 13 = true := by decide +kernel
private theorem cr_522_2_19 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 341 378 13 = true := by decide +kernel
private theorem cr_522_2_20 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 378 426 13 = true := by decide +kernel
private theorem cr_522_2_21 : checkR3Rect16 522 539 5 5 true 5 5 true 25 37 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_2 : ValidBucketRect3 522 539 5 5 true 5 5 true 25 37 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 25 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 25 + 1))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_2) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_3) (checkR3Rect16_sound cr_522_2_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_6) (checkR3Rect16_sound cr_522_2_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_9) (checkR3Rect16_sound cr_522_2_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_11) (checkR3Rect16_sound cr_522_2_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_14) (checkR3Rect16_sound cr_522_2_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_17) (checkR3Rect16_sound cr_522_2_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_2_20) (checkR3Rect16_sound cr_522_2_21))))))
private theorem cr_522_3_2 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 26 39 13 = true := by decide +kernel
private theorem cr_522_3_3 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 39 52 13 = true := by decide +kernel
private theorem cr_522_3_4 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 52 66 13 = true := by decide +kernel
private theorem cr_522_3_5 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 66 80 13 = true := by decide +kernel
private theorem cr_522_3_6 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 80 95 13 = true := by decide +kernel
private theorem cr_522_3_7 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 95 110 13 = true := by decide +kernel
private theorem cr_522_3_8 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 110 126 13 = true := by decide +kernel
private theorem cr_522_3_9 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 126 142 13 = true := by decide +kernel
private theorem cr_522_3_10 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 142 159 13 = true := by decide +kernel
private theorem cr_522_3_11 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 159 177 13 = true := by decide +kernel
private theorem cr_522_3_12 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 177 195 13 = true := by decide +kernel
private theorem cr_522_3_13 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 195 215 13 = true := by decide +kernel
private theorem cr_522_3_14 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 215 236 13 = true := by decide +kernel
private theorem cr_522_3_15 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 236 259 13 = true := by decide +kernel
private theorem cr_522_3_16 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 259 283 13 = true := by decide +kernel
private theorem cr_522_3_17 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 283 311 13 = true := by decide +kernel
private theorem cr_522_3_18 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 311 341 13 = true := by decide +kernel
private theorem cr_522_3_19 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 341 378 13 = true := by decide +kernel
private theorem cr_522_3_20 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 378 426 13 = true := by decide +kernel
private theorem cr_522_3_21 : checkR3Rect16 522 539 5 5 true 5 5 true 37 50 426 539 13 = true := by decide +kernel
private theorem vbr_522_row_3 : ValidBucketRect3 522 539 5 5 true 5 5 true 37 50 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 37 + 1)) (validBucketRect3_vacuous (by decide : 26 ≤ 37 + 1))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_2) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_3) (checkR3Rect16_sound cr_522_3_4)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_5) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_6) (checkR3Rect16_sound cr_522_3_7))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_8) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_9) (checkR3Rect16_sound cr_522_3_10))))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_11) (checkR3Rect16_sound cr_522_3_12)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_13) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_14) (checkR3Rect16_sound cr_522_3_15)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_16) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_17) (checkR3Rect16_sound cr_522_3_18))) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_19) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_3_20) (checkR3Rect16_sound cr_522_3_21))))))

theorem rect_522_part2 : ValidBucketRect3 522 539 5 5 true 5 5 true 25 50 0 539 :=
  (validBucketRect3_joinA vbr_522_row_2 vbr_522_row_3)

end Collatz.RiseCapsShort.R3_522_Part2
