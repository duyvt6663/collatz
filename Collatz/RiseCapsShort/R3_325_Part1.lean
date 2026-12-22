import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 325, 340)` Bucket `11` Part 1 (`a ∈ (0, 37]`)
-/

namespace Collatz.RiseCapsShort.R3_325_Part1

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_325_0_0 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 0 13 11 = true := by decide +kernel
private theorem cr_325_0_1 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 13 26 11 = true := by decide +kernel
private theorem cr_325_0_2 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 26 39 11 = true := by decide +kernel
private theorem cr_325_0_3 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 39 53 11 = true := by decide +kernel
private theorem cr_325_0_4 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 53 68 11 = true := by decide +kernel
private theorem cr_325_0_5 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 68 84 11 = true := by decide +kernel
private theorem cr_325_0_6 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 84 101 11 = true := by decide +kernel
private theorem cr_325_0_7 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 101 118 11 = true := by decide +kernel
private theorem cr_325_0_8 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 118 138 11 = true := by decide +kernel
private theorem cr_325_0_9 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 138 159 11 = true := by decide +kernel
private theorem cr_325_0_10 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 159 184 11 = true := by decide +kernel
private theorem cr_325_0_11 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 184 213 11 = true := by decide +kernel
private theorem cr_325_0_12 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 213 251 11 = true := by decide +kernel
private theorem cr_325_0_13 : checkR3Rect16 325 340 5 5 true 5 5 true 0 12 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_0 : ValidBucketRect3 325 340 5 5 true 5 5 true 0 12 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_0) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_1) (checkR3Rect16_sound cr_325_0_2))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_3) (checkR3Rect16_sound cr_325_0_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_5) (checkR3Rect16_sound cr_325_0_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_8) (checkR3Rect16_sound cr_325_0_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_10) (checkR3Rect16_sound cr_325_0_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_0_12) (checkR3Rect16_sound cr_325_0_13)))))
private theorem cr_325_1_1 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 13 26 11 = true := by decide +kernel
private theorem cr_325_1_2 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 26 39 11 = true := by decide +kernel
private theorem cr_325_1_3 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 39 53 11 = true := by decide +kernel
private theorem cr_325_1_4 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 53 68 11 = true := by decide +kernel
private theorem cr_325_1_5 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 68 84 11 = true := by decide +kernel
private theorem cr_325_1_6 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 84 101 11 = true := by decide +kernel
private theorem cr_325_1_7 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 101 118 11 = true := by decide +kernel
private theorem cr_325_1_8 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 118 138 11 = true := by decide +kernel
private theorem cr_325_1_9 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 138 159 11 = true := by decide +kernel
private theorem cr_325_1_10 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 159 184 11 = true := by decide +kernel
private theorem cr_325_1_11 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 184 213 11 = true := by decide +kernel
private theorem cr_325_1_12 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 213 251 11 = true := by decide +kernel
private theorem cr_325_1_13 : checkR3Rect16 325 340 5 5 true 5 5 true 12 24 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_1 : ValidBucketRect3 325 340 5 5 true 5 5 true 12 24 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 12 + 1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_1) (checkR3Rect16_sound cr_325_1_2))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_3) (checkR3Rect16_sound cr_325_1_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_5) (checkR3Rect16_sound cr_325_1_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_8) (checkR3Rect16_sound cr_325_1_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_10) (checkR3Rect16_sound cr_325_1_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_1_12) (checkR3Rect16_sound cr_325_1_13)))))
private theorem cr_325_2_1 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 13 26 11 = true := by decide +kernel
private theorem cr_325_2_2 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 26 39 11 = true := by decide +kernel
private theorem cr_325_2_3 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 39 53 11 = true := by decide +kernel
private theorem cr_325_2_4 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 53 68 11 = true := by decide +kernel
private theorem cr_325_2_5 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 68 84 11 = true := by decide +kernel
private theorem cr_325_2_6 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 84 101 11 = true := by decide +kernel
private theorem cr_325_2_7 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 101 118 11 = true := by decide +kernel
private theorem cr_325_2_8 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 118 138 11 = true := by decide +kernel
private theorem cr_325_2_9 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 138 159 11 = true := by decide +kernel
private theorem cr_325_2_10 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 159 184 11 = true := by decide +kernel
private theorem cr_325_2_11 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 184 213 11 = true := by decide +kernel
private theorem cr_325_2_12 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 213 251 11 = true := by decide +kernel
private theorem cr_325_2_13 : checkR3Rect16 325 340 5 5 true 5 5 true 24 37 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_2 : ValidBucketRect3 325 340 5 5 true 5 5 true 24 37 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 24 + 1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_1) (checkR3Rect16_sound cr_325_2_2))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_3) (checkR3Rect16_sound cr_325_2_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_5) (checkR3Rect16_sound cr_325_2_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_8) (checkR3Rect16_sound cr_325_2_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_10) (checkR3Rect16_sound cr_325_2_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_2_12) (checkR3Rect16_sound cr_325_2_13)))))

theorem rect_325_part1 : ValidBucketRect3 325 340 5 5 true 5 5 true 0 37 0 340 :=
  (validBucketRect3_joinA vbr_325_row_0 (validBucketRect3_joinA vbr_325_row_1 vbr_325_row_2))

end Collatz.RiseCapsShort.R3_325_Part1
