import Collatz.RiseCapsFastR3

/-!
# In-Kernel Short 3-Rise Certificates `(3, 122, 135)`, `(3, 203, 216)`, and `(3, 325, 340)`
-/

namespace Collatz.RiseCapsShortR3a

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

/-! ### Certificate `(3, 122, 135)` (`t = 14`, `H = 5`) -/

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

/-! ### Certificate `(3, 203, 216)` (`t = 14`, `H = 5`) -/

private theorem ctab_203_216_0 : checkTablesR3Fast28Range 203 216 0 203 = true := by decide +kernel
private theorem tab_203_216 : ValidTablesRange3 203 216 0 203 := (checkTablesR3Fast28Range_sound ctab_203_216_0)

private theorem c3_203_216_00_0 : checkR3BitSlice16 203 216 1 4 false 1 4 false 0 65538 6 = true := by decide +kernel
private theorem vb3_203_216_00 : ValidBucketSlice3 203 216 1 4 false 1 4 false 0 65538 := (checkR3BitSlice16_sound tab_203_216 c3_203_216_00_0)

private theorem c3_203_216_01_0 : checkR3BitSlice16 203 216 1 4 false 5 5 true 0 1048578 8 = true := by decide +kernel
private theorem vb3_203_216_01 : ValidBucketSlice3 203 216 1 4 false 5 5 true 0 1048578 := (checkR3BitSlice16_sound tab_203_216 c3_203_216_01_0)

private theorem c3_203_216_10_0 : checkR3BitSlice16 203 216 5 5 true 1 4 false 0 1048578 8 = true := by decide +kernel
private theorem vb3_203_216_10 : ValidBucketSlice3 203 216 5 5 true 1 4 false 0 1048578 := (checkR3BitSlice16_sound tab_203_216 c3_203_216_10_0)

private theorem c3_203_216_11_0 : checkR3BitSlice16 203 216 5 5 true 5 5 true 0 4194304 9 = true := by decide +kernel
private theorem c3_203_216_11_1 : checkR3BitSlice16 203 216 5 5 true 5 5 true 4194304 8388608 9 = true := by decide +kernel
private theorem c3_203_216_11_2 : checkR3BitSlice16 203 216 5 5 true 5 5 true 8388608 12582912 9 = true := by decide +kernel
private theorem c3_203_216_11_3 : checkR3BitSlice16 203 216 5 5 true 5 5 true 12582912 16777218 9 = true := by decide +kernel
private theorem vb3_203_216_11 : ValidBucketSlice3 203 216 5 5 true 5 5 true 0 16777218 := (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_203_216 c3_203_216_11_0) (checkR3BitSlice16_sound tab_203_216 c3_203_216_11_1)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_203_216 c3_203_216_11_2) (checkR3BitSlice16_sound tab_203_216 c3_203_216_11_3)))

theorem riseCap_3_203_216 : RiseCap.Valid 3 203 216 :=
  validBuckets3_to_valid (H := 5) (by decide) vb3_203_216_00 vb3_203_216_01 vb3_203_216_10 vb3_203_216_11

/-! ### Certificate `(3, 325, 340)` (`t = 16`, `H = 5`) -/

private theorem ctab_325_340_0 : checkTablesR3Fast28Range 325 340 0 165 = true := by decide +kernel
private theorem ctab_325_340_1 : checkTablesR3Fast28Range 325 340 165 325 = true := by decide +kernel
private theorem tab_325_340 : ValidTablesRange3 325 340 0 325 := (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_325_340_0) (checkTablesR3Fast28Range_sound ctab_325_340_1))

private theorem c3_325_340_00_0 : checkR3BitSlice16 325 340 1 4 false 1 4 false 0 262146 7 = true := by decide +kernel
private theorem vb3_325_340_00 : ValidBucketSlice3 325 340 1 4 false 1 4 false 0 262146 := (checkR3BitSlice16_sound tab_325_340 c3_325_340_00_0)

private theorem c3_325_340_01_0 : checkR3BitSlice16 325 340 1 4 false 5 5 true 0 4194306 9 = true := by decide +kernel
private theorem vb3_325_340_01 : ValidBucketSlice3 325 340 1 4 false 5 5 true 0 4194306 := (checkR3BitSlice16_sound tab_325_340 c3_325_340_01_0)

private theorem c3_325_340_10_0 : checkR3BitSlice16 325 340 5 5 true 1 4 false 0 4194306 9 = true := by decide +kernel
private theorem vb3_325_340_10 : ValidBucketSlice3 325 340 5 5 true 1 4 false 0 4194306 := (checkR3BitSlice16_sound tab_325_340 c3_325_340_10_0)

private theorem c3_325_340_11_0 : checkR3BitSlice16 325 340 5 5 true 5 5 true 0 8388608 10 = true := by decide +kernel
private theorem c3_325_340_11_1 : checkR3BitSlice16 325 340 5 5 true 5 5 true 8388608 16777216 10 = true := by decide +kernel
private theorem c3_325_340_11_2 : checkR3BitSlice16 325 340 5 5 true 5 5 true 16777216 25165824 10 = true := by decide +kernel
private theorem c3_325_340_11_3 : checkR3BitSlice16 325 340 5 5 true 5 5 true 25165824 33554432 10 = true := by decide +kernel
private theorem c3_325_340_11_4 : checkR3BitSlice16 325 340 5 5 true 5 5 true 33554432 41943040 10 = true := by decide +kernel
private theorem c3_325_340_11_5 : checkR3BitSlice16 325 340 5 5 true 5 5 true 41943040 50331648 10 = true := by decide +kernel
private theorem c3_325_340_11_6 : checkR3BitSlice16 325 340 5 5 true 5 5 true 50331648 58720256 10 = true := by decide +kernel
private theorem c3_325_340_11_7 : checkR3BitSlice16 325 340 5 5 true 5 5 true 58720256 67108866 10 = true := by decide +kernel
private theorem vb3_325_340_11 : ValidBucketSlice3 325 340 5 5 true 5 5 true 0 67108866 := (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_0) (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_1)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_2) (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_3))) (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_4) (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_5)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_6) (checkR3BitSlice16_sound tab_325_340 c3_325_340_11_7))))

theorem riseCap_3_325_340 : RiseCap.Valid 3 325 340 :=
  validBuckets3_to_valid (H := 5) (by decide) vb3_325_340_00 vb3_325_340_01 vb3_325_340_10 vb3_325_340_11

end Collatz.RiseCapsShortR3a
