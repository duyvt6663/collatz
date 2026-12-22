import Collatz.RiseCapsFastR3

/-!
# In-Kernel 3-Rise Certificate `(3, 122, 135)`
-/

namespace Collatz.RiseCapsShort.R3_122

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

private theorem ctab_122_135_0 : checkTablesR3Fast28Range 122 135 0 122 = true := by decide +kernel
private theorem tab_122_135 : ValidTablesRange3 122 135 0 122 := (checkTablesR3Fast28Range_sound ctab_122_135_0)

private theorem c3_122_135_00_0 : checkR3BitSlice16 122 135 1 4 false 1 4 false 0 65538 6 = true := by decide +kernel
private theorem vb3_122_135_00 : ValidBucketSlice3 122 135 1 4 false 1 4 false 0 65538 := (checkR3BitSlice16_sound tab_122_135 c3_122_135_00_0)

private theorem c3_122_135_01_0 : checkR3BitSlice16 122 135 1 4 false 5 5 true 0 1048578 8 = true := by decide +kernel
private theorem vb3_122_135_01 : ValidBucketSlice3 122 135 1 4 false 5 5 true 0 1048578 := (checkR3BitSlice16_sound tab_122_135 c3_122_135_01_0)

private theorem c3_122_135_10_0 : checkR3BitSlice16 122 135 5 5 true 1 4 false 0 1048578 8 = true := by decide +kernel
private theorem vb3_122_135_10 : ValidBucketSlice3 122 135 5 5 true 1 4 false 0 1048578 := (checkR3BitSlice16_sound tab_122_135 c3_122_135_10_0)

private theorem c3_122_135_11_0 : checkR3BitSlice16 122 135 5 5 true 5 5 true 0 8388608 9 = true := by decide +kernel
private theorem c3_122_135_11_1 : checkR3BitSlice16 122 135 5 5 true 5 5 true 8388608 16777218 9 = true := by decide +kernel
private theorem vb3_122_135_11 : ValidBucketSlice3 122 135 5 5 true 5 5 true 0 16777218 := (validBucketSlice3_join (checkR3BitSlice16_sound tab_122_135 c3_122_135_11_0) (checkR3BitSlice16_sound tab_122_135 c3_122_135_11_1))

theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 :=
  validBuckets3_to_valid (H := 5) (by decide) vb3_122_135_00 vb3_122_135_01 vb3_122_135_10 vb3_122_135_11

end Collatz.RiseCapsShort.R3_122
