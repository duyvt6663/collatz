import Collatz.RiseCapsFastR3

/-!
# In-Kernel 3-Rise Certificate `(3, 522, 539)` — Tables and Small-Fall Buckets `00, 01, 10`
-/

namespace Collatz.RiseCapsShort.R3_522_Base

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem ctab_522_0 : checkTablesR3Fast28Range 522 539 0 90 = true := by decide +kernel
private theorem ctab_522_1 : checkTablesR3Fast28Range 522 539 90 180 = true := by decide +kernel
private theorem ctab_522_2 : checkTablesR3Fast28Range 522 539 180 270 = true := by decide +kernel
private theorem ctab_522_3 : checkTablesR3Fast28Range 522 539 270 360 = true := by decide +kernel
private theorem ctab_522_4 : checkTablesR3Fast28Range 522 539 360 445 = true := by decide +kernel
private theorem ctab_522_5 : checkTablesR3Fast28Range 522 539 445 522 = true := by decide +kernel
theorem tab_522_539 : ValidTablesRange3 522 539 0 522 := (validTablesRange3_join (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_0) (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_1) (checkTablesR3Fast28Range_sound ctab_522_2))) (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_3) (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_4) (checkTablesR3Fast28Range_sound ctab_522_5))))

private theorem cr_522_00_0_0 : checkR3Rect16 522 539 1 4 false 1 4 false 0 522 0 539 8 = true := by decide +kernel
private theorem vbr_522_00_row_0 : ValidBucketRect3 522 539 1 4 false 1 4 false 0 522 0 539 := (checkR3Rect16_sound cr_522_00_0_0)
theorem vb3_522_539_00 : ValidBucketSlice3 522 539 1 4 false 1 4 false 0 1048578 :=
  validBucketRect3_to_slice (by decide) tab_522_539 vbr_522_00_row_0

private theorem cr_522_01_0_0 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 0 35 9 = true := by decide +kernel
private theorem cr_522_01_0_1 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 35 73 9 = true := by decide +kernel
private theorem cr_522_01_0_2 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 73 114 9 = true := by decide +kernel
private theorem cr_522_01_0_3 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 114 159 9 = true := by decide +kernel
private theorem cr_522_01_0_4 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 159 210 9 = true := by decide +kernel
private theorem cr_522_01_0_5 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 210 271 9 = true := by decide +kernel
private theorem cr_522_01_0_6 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 271 350 9 = true := by decide +kernel
private theorem cr_522_01_0_7 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 350 539 9 = true := by decide +kernel
private theorem vbr_522_01_row_0 : ValidBucketRect3 522 539 1 4 false 5 5 true 0 522 0 539 := (validBucketRect3_joinS (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_01_0_0) (checkR3Rect16_sound cr_522_01_0_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_01_0_2) (checkR3Rect16_sound cr_522_01_0_3))) (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_522_01_0_4) (checkR3Rect16_sound cr_522_01_0_5)) (validBucketRect3_joinS (checkR3Rect16_sound cr_522_01_0_6) (checkR3Rect16_sound cr_522_01_0_7))))
theorem vb3_522_539_01 : ValidBucketSlice3 522 539 1 4 false 5 5 true 0 16777218 :=
  validBucketRect3_to_slice (by decide) tab_522_539 vbr_522_01_row_0

private theorem cr_522_10_0_0 : checkR3Rect16 522 539 5 5 true 1 4 false 0 34 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_0 : ValidBucketRect3 522 539 5 5 true 1 4 false 0 34 0 539 := (checkR3Rect16_sound cr_522_10_0_0)
private theorem cr_522_10_1_0 : checkR3Rect16 522 539 5 5 true 1 4 false 34 70 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_1 : ValidBucketRect3 522 539 5 5 true 1 4 false 34 70 0 539 := (checkR3Rect16_sound cr_522_10_1_0)
private theorem cr_522_10_2_0 : checkR3Rect16 522 539 5 5 true 1 4 false 70 109 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_2 : ValidBucketRect3 522 539 5 5 true 1 4 false 70 109 0 539 := (checkR3Rect16_sound cr_522_10_2_0)
private theorem cr_522_10_3_0 : checkR3Rect16 522 539 5 5 true 1 4 false 109 152 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_3 : ValidBucketRect3 522 539 5 5 true 1 4 false 109 152 0 539 := (checkR3Rect16_sound cr_522_10_3_0)
private theorem cr_522_10_4_0 : checkR3Rect16 522 539 5 5 true 1 4 false 152 201 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_4 : ValidBucketRect3 522 539 5 5 true 1 4 false 152 201 0 539 := (checkR3Rect16_sound cr_522_10_4_0)
private theorem cr_522_10_5_0 : checkR3Rect16 522 539 5 5 true 1 4 false 201 259 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_5 : ValidBucketRect3 522 539 5 5 true 1 4 false 201 259 0 539 := (checkR3Rect16_sound cr_522_10_5_0)
private theorem cr_522_10_6_0 : checkR3Rect16 522 539 5 5 true 1 4 false 259 334 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_6 : ValidBucketRect3 522 539 5 5 true 1 4 false 259 334 0 539 := (checkR3Rect16_sound cr_522_10_6_0)
private theorem cr_522_10_7_0 : checkR3Rect16 522 539 5 5 true 1 4 false 334 522 0 539 9 = true := by decide +kernel
private theorem vbr_522_10_row_7 : ValidBucketRect3 522 539 5 5 true 1 4 false 334 522 0 539 := (checkR3Rect16_sound cr_522_10_7_0)
theorem vb3_522_539_10 : ValidBucketSlice3 522 539 5 5 true 1 4 false 0 16777218 :=
  validBucketRect3_to_slice (by decide) tab_522_539 (validBucketRect3_joinA (validBucketRect3_joinA (validBucketRect3_joinA vbr_522_10_row_0 vbr_522_10_row_1) (validBucketRect3_joinA vbr_522_10_row_2 vbr_522_10_row_3)) (validBucketRect3_joinA (validBucketRect3_joinA vbr_522_10_row_4 vbr_522_10_row_5) (validBucketRect3_joinA vbr_522_10_row_6 vbr_522_10_row_7)))

end Collatz.RiseCapsShort.R3_522_Base
