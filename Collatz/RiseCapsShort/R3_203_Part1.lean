import Collatz.RiseCapsFastR3

/-!
# Low-Memory Sub-Rectangle 3-Rise Certificate `(3, 203, 216)` Bucket `11` Part 1 (`a ∈ (0, 203]`)
-/

namespace Collatz.RiseCapsShort.R3_203_Part1

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem cr_203_0_0 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 0 15 9 = true := by decide +kernel
private theorem cr_203_0_1 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 15 30 9 = true := by decide +kernel
private theorem cr_203_0_2 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 30 46 9 = true := by decide +kernel
private theorem cr_203_0_3 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 46 64 9 = true := by decide +kernel
private theorem cr_203_0_4 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 64 85 9 = true := by decide +kernel
private theorem cr_203_0_5 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 85 109 9 = true := by decide +kernel
private theorem cr_203_0_6 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 109 141 9 = true := by decide +kernel
private theorem cr_203_0_7 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_0 : ValidBucketRect3 203 216 5 5 true 5 5 true 0 13 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_0_0) (checkR3Rect16_sound cr_203_0_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_0_2) (checkR3Rect16_sound cr_203_0_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_0_4) (checkR3Rect16_sound cr_203_0_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_0_6) (checkR3Rect16_sound cr_203_0_7))))
private theorem cr_203_1_0 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 0 15 9 = true := by decide +kernel
private theorem cr_203_1_1 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 15 30 9 = true := by decide +kernel
private theorem cr_203_1_2 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 30 46 9 = true := by decide +kernel
private theorem cr_203_1_3 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 46 64 9 = true := by decide +kernel
private theorem cr_203_1_4 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 64 85 9 = true := by decide +kernel
private theorem cr_203_1_5 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 85 109 9 = true := by decide +kernel
private theorem cr_203_1_6 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 109 141 9 = true := by decide +kernel
private theorem cr_203_1_7 : checkR3Rect16 203 216 5 5 true 5 5 true 13 27 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_1 : ValidBucketRect3 203 216 5 5 true 5 5 true 13 27 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_1_0) (checkR3Rect16_sound cr_203_1_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_1_2) (checkR3Rect16_sound cr_203_1_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_1_4) (checkR3Rect16_sound cr_203_1_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_1_6) (checkR3Rect16_sound cr_203_1_7))))
private theorem cr_203_2_1 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 15 30 9 = true := by decide +kernel
private theorem cr_203_2_2 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 30 46 9 = true := by decide +kernel
private theorem cr_203_2_3 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 46 64 9 = true := by decide +kernel
private theorem cr_203_2_4 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 64 85 9 = true := by decide +kernel
private theorem cr_203_2_5 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 85 109 9 = true := by decide +kernel
private theorem cr_203_2_6 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 109 141 9 = true := by decide +kernel
private theorem cr_203_2_7 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_2 : ValidBucketRect3 203 216 5 5 true 5 5 true 27 42 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 27 + 1)) (checkR3Rect16_sound cr_203_2_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_2_2) (checkR3Rect16_sound cr_203_2_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_2_4) (checkR3Rect16_sound cr_203_2_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_2_6) (checkR3Rect16_sound cr_203_2_7))))
private theorem cr_203_3_2 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 30 46 9 = true := by decide +kernel
private theorem cr_203_3_3 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 46 64 9 = true := by decide +kernel
private theorem cr_203_3_4 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 64 85 9 = true := by decide +kernel
private theorem cr_203_3_5 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 85 109 9 = true := by decide +kernel
private theorem cr_203_3_6 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 109 141 9 = true := by decide +kernel
private theorem cr_203_3_7 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_3 : ValidBucketRect3 203 216 5 5 true 5 5 true 42 58 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 42 + 1)) (validBucketRect3_vacuous (by decide : 30 ≤ 42 + 1))) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_3_2) (checkR3Rect16_sound cr_203_3_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_3_4) (checkR3Rect16_sound cr_203_3_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_3_6) (checkR3Rect16_sound cr_203_3_7))))
private theorem cr_203_4_3 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 46 64 9 = true := by decide +kernel
private theorem cr_203_4_4 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 64 85 9 = true := by decide +kernel
private theorem cr_203_4_5 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 85 109 9 = true := by decide +kernel
private theorem cr_203_4_6 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 109 141 9 = true := by decide +kernel
private theorem cr_203_4_7 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_4 : ValidBucketRect3 203 216 5 5 true 5 5 true 58 77 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 58 + 1)) (validBucketRect3_vacuous (by decide : 30 ≤ 58 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 46 ≤ 58 + 1)) (checkR3Rect16_sound cr_203_4_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_4_4) (checkR3Rect16_sound cr_203_4_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_4_6) (checkR3Rect16_sound cr_203_4_7))))
private theorem cr_203_5_4 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 64 85 9 = true := by decide +kernel
private theorem cr_203_5_5 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 85 109 9 = true := by decide +kernel
private theorem cr_203_5_6 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 109 141 9 = true := by decide +kernel
private theorem cr_203_5_7 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_5 : ValidBucketRect3 203 216 5 5 true 5 5 true 77 99 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 77 + 1)) (validBucketRect3_vacuous (by decide : 30 ≤ 77 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 46 ≤ 77 + 1)) (validBucketRect3_vacuous (by decide : 64 ≤ 77 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_203_5_4) (checkR3Rect16_sound cr_203_5_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_5_6) (checkR3Rect16_sound cr_203_5_7))))
private theorem cr_203_6_5 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 85 109 9 = true := by decide +kernel
private theorem cr_203_6_6 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 109 141 9 = true := by decide +kernel
private theorem cr_203_6_7 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_6 : ValidBucketRect3 203 216 5 5 true 5 5 true 99 128 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 99 + 1)) (validBucketRect3_vacuous (by decide : 30 ≤ 99 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 46 ≤ 99 + 1)) (validBucketRect3_vacuous (by decide : 64 ≤ 99 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 85 ≤ 99 + 1)) (checkR3Rect16_sound cr_203_6_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_6_6) (checkR3Rect16_sound cr_203_6_7))))
private theorem cr_203_7_6 : checkR3Rect16 203 216 5 5 true 5 5 true 128 203 109 141 9 = true := by decide +kernel
private theorem cr_203_7_7 : checkR3Rect16 203 216 5 5 true 5 5 true 128 203 141 216 9 = true := by decide +kernel
private theorem vbr_203_row_7 : ValidBucketRect3 203 216 5 5 true 5 5 true 128 203 0 216 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 15 ≤ 128 + 1)) (validBucketRect3_vacuous (by decide : 30 ≤ 128 + 1))) (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 46 ≤ 128 + 1)) (validBucketRect3_vacuous (by decide : 64 ≤ 128 + 1)))) (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_vacuous (by decide : 85 ≤ 128 + 1)) (validBucketRect3_vacuous (by decide : 109 ≤ 128 + 1))) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_7_6) (checkR3Rect16_sound cr_203_7_7))))

theorem rect_203_part1 : ValidBucketRect3 203 216 5 5 true 5 5 true 0 203 0 216 :=
  (validBucketRect3_joinA (validBucketRect3_joinA (validBucketRect3_joinA vbr_203_row_0 vbr_203_row_1) (validBucketRect3_joinA vbr_203_row_2 vbr_203_row_3)) (validBucketRect3_joinA (validBucketRect3_joinA vbr_203_row_4 vbr_203_row_5) (validBucketRect3_joinA vbr_203_row_6 vbr_203_row_7)))

end Collatz.RiseCapsShort.R3_203_Part1
