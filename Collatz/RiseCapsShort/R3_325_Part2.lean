import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 325, 340)` Bucket `11` Part 2 (`a ∈ (37, 94]`)
-/

namespace Collatz.RiseCapsShort.R3_325_Part2

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_325_3_2 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 26 39 11 = true := by decide +kernel
private theorem cr_325_3_3 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 39 53 11 = true := by decide +kernel
private theorem cr_325_3_4 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 53 68 11 = true := by decide +kernel
private theorem cr_325_3_5 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 68 84 11 = true := by decide +kernel
private theorem cr_325_3_6 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 84 101 11 = true := by decide +kernel
private theorem cr_325_3_7 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 101 118 11 = true := by decide +kernel
private theorem cr_325_3_8 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 118 138 11 = true := by decide +kernel
private theorem cr_325_3_9 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 138 159 11 = true := by decide +kernel
private theorem cr_325_3_10 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 159 184 11 = true := by decide +kernel
private theorem cr_325_3_11 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 184 213 11 = true := by decide +kernel
private theorem cr_325_3_12 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 213 251 11 = true := by decide +kernel
private theorem cr_325_3_13 : checkR3Rect16 325 340 5 5 true 5 5 true 37 50 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_3 : ValidBucketRect3 325 340 5 5 true 5 5 true 37 50 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 37 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 26 ≤ 37 + 1)) (checkR3Rect16_sound cr_325_3_2))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_3) (checkR3Rect16_sound cr_325_3_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_5) (checkR3Rect16_sound cr_325_3_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_8) (checkR3Rect16_sound cr_325_3_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_10) (checkR3Rect16_sound cr_325_3_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_3_12) (checkR3Rect16_sound cr_325_3_13)))))
private theorem cr_325_4_3 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 39 53 11 = true := by decide +kernel
private theorem cr_325_4_4 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 53 68 11 = true := by decide +kernel
private theorem cr_325_4_5 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 68 84 11 = true := by decide +kernel
private theorem cr_325_4_6 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 84 101 11 = true := by decide +kernel
private theorem cr_325_4_7 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 101 118 11 = true := by decide +kernel
private theorem cr_325_4_8 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 118 138 11 = true := by decide +kernel
private theorem cr_325_4_9 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 138 159 11 = true := by decide +kernel
private theorem cr_325_4_10 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 159 184 11 = true := by decide +kernel
private theorem cr_325_4_11 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 184 213 11 = true := by decide +kernel
private theorem cr_325_4_12 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 213 251 11 = true := by decide +kernel
private theorem cr_325_4_13 : checkR3Rect16 325 340 5 5 true 5 5 true 50 64 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_4 : ValidBucketRect3 325 340 5 5 true 5 5 true 50 64 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 50 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 26 ≤ 50 + 1)) (validBucketRect3_vacuous (by decide : 39 ≤ 50 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_3) (checkR3Rect16_sound cr_325_4_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_5) (checkR3Rect16_sound cr_325_4_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_8) (checkR3Rect16_sound cr_325_4_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_10) (checkR3Rect16_sound cr_325_4_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_4_12) (checkR3Rect16_sound cr_325_4_13)))))
private theorem cr_325_5_4 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 53 68 11 = true := by decide +kernel
private theorem cr_325_5_5 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 68 84 11 = true := by decide +kernel
private theorem cr_325_5_6 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 84 101 11 = true := by decide +kernel
private theorem cr_325_5_7 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 101 118 11 = true := by decide +kernel
private theorem cr_325_5_8 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 118 138 11 = true := by decide +kernel
private theorem cr_325_5_9 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 138 159 11 = true := by decide +kernel
private theorem cr_325_5_10 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 159 184 11 = true := by decide +kernel
private theorem cr_325_5_11 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 184 213 11 = true := by decide +kernel
private theorem cr_325_5_12 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 213 251 11 = true := by decide +kernel
private theorem cr_325_5_13 : checkR3Rect16 325 340 5 5 true 5 5 true 64 78 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_5 : ValidBucketRect3 325 340 5 5 true 5 5 true 64 78 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 64 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 26 ≤ 64 + 1)) (validBucketRect3_vacuous (by decide : 39 ≤ 64 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 53 ≤ 64 + 1)) (checkR3Rect16_sound cr_325_5_4)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_5_5) (checkR3Rect16_sound cr_325_5_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_5_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_5_8) (checkR3Rect16_sound cr_325_5_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_5_10) (checkR3Rect16_sound cr_325_5_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_5_12) (checkR3Rect16_sound cr_325_5_13)))))
private theorem cr_325_6_5 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 68 84 11 = true := by decide +kernel
private theorem cr_325_6_6 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 84 101 11 = true := by decide +kernel
private theorem cr_325_6_7 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 101 118 11 = true := by decide +kernel
private theorem cr_325_6_8 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 118 138 11 = true := by decide +kernel
private theorem cr_325_6_9 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 138 159 11 = true := by decide +kernel
private theorem cr_325_6_10 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 159 184 11 = true := by decide +kernel
private theorem cr_325_6_11 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 184 213 11 = true := by decide +kernel
private theorem cr_325_6_12 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 213 251 11 = true := by decide +kernel
private theorem cr_325_6_13 : checkR3Rect16 325 340 5 5 true 5 5 true 78 94 251 340 11 = true := by decide +kernel
private theorem vbr_325_row_6 : ValidBucketRect3 325 340 5 5 true 5 5 true 78 94 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 13 ≤ 78 + 1)) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 26 ≤ 78 + 1)) (validBucketRect3_vacuous (by decide : 39 ≤ 78 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 53 ≤ 78 + 1)) (validBucketRect3_vacuous (by decide : 68 ≤ 78 + 1))) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_6_5) (checkR3Rect16_sound cr_325_6_6)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_6_7) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_6_8) (checkR3Rect16_sound cr_325_6_9))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_6_10) (checkR3Rect16_sound cr_325_6_11)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_6_12) (checkR3Rect16_sound cr_325_6_13)))))

theorem rect_325_part2 : ValidBucketRect3 325 340 5 5 true 5 5 true 37 94 0 340 :=
  (validBucketRect3_joinA (validBucketRect3_joinA vbr_325_row_3 vbr_325_row_4) (validBucketRect3_joinA vbr_325_row_5 vbr_325_row_6))

end Collatz.RiseCapsShort.R3_325_Part2
