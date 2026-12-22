import Collatz.RiseCapsFastR3

/-!
# In-Kernel 3-Rise Certificate `(3, 203, 216)` — Tables and Small-Fall Buckets `00, 01, 10`
-/

namespace Collatz.RiseCapsShort.R3_203_Base

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem ctab_203_0 : checkTablesR3Fast28Range 203 216 0 203 = true := by decide +kernel
theorem tab_203_216 : ValidTablesRange3 203 216 0 203 := (checkTablesR3Fast28Range_sound ctab_203_0)

private theorem cr_203_00_0_0 : checkR3Rect16 203 216 1 4 false 1 4 false 0 203 0 216 6 = true := by decide +kernel
private theorem vbr_203_00_row_0 : ValidBucketRect3 203 216 1 4 false 1 4 false 0 203 0 216 := (checkR3Rect16_sound cr_203_00_0_0)
theorem vb3_203_216_00 : ValidBucketSlice3 203 216 1 4 false 1 4 false 0 65538 :=
  validBucketRect3_to_slice (by decide) tab_203_216 vbr_203_00_row_0

private theorem cr_203_01_0_0 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 0 40 7 = true := by decide +kernel
private theorem cr_203_01_0_1 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 40 92 7 = true := by decide +kernel
private theorem cr_203_01_0_2 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 92 216 7 = true := by decide +kernel
private theorem vbr_203_01_row_0 : ValidBucketRect3 203 216 1 4 false 5 5 true 0 203 0 216 := (validBucketRect3_joinS (checkR3Rect16_sound cr_203_01_0_0) (validBucketRect3_joinS (checkR3Rect16_sound cr_203_01_0_1) (checkR3Rect16_sound cr_203_01_0_2)))
theorem vb3_203_216_01 : ValidBucketSlice3 203 216 1 4 false 5 5 true 0 1048578 :=
  validBucketRect3_to_slice (by decide) tab_203_216 vbr_203_01_row_0

private theorem cr_203_10_0_0 : checkR3Rect16 203 216 5 5 true 1 4 false 0 37 0 216 7 = true := by decide +kernel
private theorem vbr_203_10_row_0 : ValidBucketRect3 203 216 5 5 true 1 4 false 0 37 0 216 := (checkR3Rect16_sound cr_203_10_0_0)
private theorem cr_203_10_1_0 : checkR3Rect16 203 216 5 5 true 1 4 false 37 84 0 216 7 = true := by decide +kernel
private theorem vbr_203_10_row_1 : ValidBucketRect3 203 216 5 5 true 1 4 false 37 84 0 216 := (checkR3Rect16_sound cr_203_10_1_0)
private theorem cr_203_10_2_0 : checkR3Rect16 203 216 5 5 true 1 4 false 84 203 0 216 7 = true := by decide +kernel
private theorem vbr_203_10_row_2 : ValidBucketRect3 203 216 5 5 true 1 4 false 84 203 0 216 := (checkR3Rect16_sound cr_203_10_2_0)
theorem vb3_203_216_10 : ValidBucketSlice3 203 216 5 5 true 1 4 false 0 1048578 :=
  validBucketRect3_to_slice (by decide) tab_203_216 (validBucketRect3_joinA vbr_203_10_row_0 (validBucketRect3_joinA vbr_203_10_row_1 vbr_203_10_row_2))

end Collatz.RiseCapsShort.R3_203_Base
