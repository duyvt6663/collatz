import Collatz.RiseCapsFastR3

/-!
# In-Kernel 3-Rise Certificate `(3, 325, 340)` — Tables and Small-Fall Buckets `00, 01, 10`
-/

namespace Collatz.RiseCapsShort.R3_325_Base

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem ctab_325_0 : checkTablesR3Fast28Range 325 340 0 165 = true := by decide +kernel
private theorem ctab_325_1 : checkTablesR3Fast28Range 325 340 165 325 = true := by decide +kernel
theorem tab_325_340 : ValidTablesRange3 325 340 0 325 := (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_325_0) (checkTablesR3Fast28Range_sound ctab_325_1))

private theorem cr_325_00_0_0 : checkR3Rect16 325 340 1 4 false 1 4 false 0 325 0 340 7 = true := by decide +kernel
private theorem vbr_325_00_row_0 : ValidBucketRect3 325 340 1 4 false 1 4 false 0 325 0 340 := (checkR3Rect16_sound cr_325_00_0_0)
theorem vb3_325_340_00 : ValidBucketSlice3 325 340 1 4 false 1 4 false 0 262146 :=
  validBucketRect3_to_slice (by decide) tab_325_340 vbr_325_00_row_0

private theorem cr_325_01_0_0 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 0 46 8 = true := by decide +kernel
private theorem cr_325_01_0_1 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 46 101 8 = true := by decide +kernel
private theorem cr_325_01_0_2 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 101 171 8 = true := by decide +kernel
private theorem cr_325_01_0_3 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 171 340 8 = true := by decide +kernel
private theorem vbr_325_01_row_0 : ValidBucketRect3 325 340 1 4 false 5 5 true 0 325 0 340 := (validBucketRect3_joinS (validBucketRect3_joinS (checkR3Rect16_sound cr_325_01_0_0) (checkR3Rect16_sound cr_325_01_0_1)) (validBucketRect3_joinS (checkR3Rect16_sound cr_325_01_0_2) (checkR3Rect16_sound cr_325_01_0_3)))
theorem vb3_325_340_01 : ValidBucketSlice3 325 340 1 4 false 5 5 true 0 4194306 :=
  validBucketRect3_to_slice (by decide) tab_325_340 vbr_325_01_row_0

private theorem cr_325_10_0_0 : checkR3Rect16 325 340 5 5 true 1 4 false 0 43 0 340 8 = true := by decide +kernel
private theorem vbr_325_10_row_0 : ValidBucketRect3 325 340 5 5 true 1 4 false 0 43 0 340 := (checkR3Rect16_sound cr_325_10_0_0)
private theorem cr_325_10_1_0 : checkR3Rect16 325 340 5 5 true 1 4 false 43 94 0 340 8 = true := by decide +kernel
private theorem vbr_325_10_row_1 : ValidBucketRect3 325 340 5 5 true 1 4 false 43 94 0 340 := (checkR3Rect16_sound cr_325_10_1_0)
private theorem cr_325_10_2_0 : checkR3Rect16 325 340 5 5 true 1 4 false 94 160 0 340 8 = true := by decide +kernel
private theorem vbr_325_10_row_2 : ValidBucketRect3 325 340 5 5 true 1 4 false 94 160 0 340 := (checkR3Rect16_sound cr_325_10_2_0)
private theorem cr_325_10_3_0 : checkR3Rect16 325 340 5 5 true 1 4 false 160 325 0 340 8 = true := by decide +kernel
private theorem vbr_325_10_row_3 : ValidBucketRect3 325 340 5 5 true 1 4 false 160 325 0 340 := (checkR3Rect16_sound cr_325_10_3_0)
theorem vb3_325_340_10 : ValidBucketSlice3 325 340 5 5 true 1 4 false 0 4194306 :=
  validBucketRect3_to_slice (by decide) tab_325_340 (validBucketRect3_joinA (validBucketRect3_joinA vbr_325_10_row_0 vbr_325_10_row_1) (validBucketRect3_joinA vbr_325_10_row_2 vbr_325_10_row_3))

end Collatz.RiseCapsShort.R3_325_Base
