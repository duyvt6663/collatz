import Collatz.RiseCapsFastR3

/-!
# In-Kernel Short 3-Rise Certificate `(3, 522, 539)`
-/

namespace Collatz.RiseCapsShortR3b

open Collatz.RiseCaps Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

/-! ### Certificate `(3, 522, 539)` (`t = 18`, `H = 5`) -/

private theorem ctab_522_539_0 : checkTablesR3Fast28Range 522 539 0 135 = true := by decide +kernel
private theorem ctab_522_539_1 : checkTablesR3Fast28Range 522 539 135 265 = true := by decide +kernel
private theorem ctab_522_539_2 : checkTablesR3Fast28Range 522 539 265 395 = true := by decide +kernel
private theorem ctab_522_539_3 : checkTablesR3Fast28Range 522 539 395 522 = true := by decide +kernel
private theorem tab_522_539 : ValidTablesRange3 522 539 0 522 := (validTablesRange3_join (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_539_0) (checkTablesR3Fast28Range_sound ctab_522_539_1)) (validTablesRange3_join (checkTablesR3Fast28Range_sound ctab_522_539_2) (checkTablesR3Fast28Range_sound ctab_522_539_3)))

private theorem c3_522_539_00_0 : checkR3BitSlice16 522 539 1 4 false 1 4 false 0 1048578 8 = true := by decide +kernel
private theorem vb3_522_539_00 : ValidBucketSlice3 522 539 1 4 false 1 4 false 0 1048578 := (checkR3BitSlice16_sound tab_522_539 c3_522_539_00_0)

private theorem c3_522_539_01_0 : checkR3BitSlice16 522 539 1 4 false 5 5 true 0 4194304 10 = true := by decide +kernel
private theorem c3_522_539_01_1 : checkR3BitSlice16 522 539 1 4 false 5 5 true 4194304 8388608 10 = true := by decide +kernel
private theorem c3_522_539_01_2 : checkR3BitSlice16 522 539 1 4 false 5 5 true 8388608 12582912 10 = true := by decide +kernel
private theorem c3_522_539_01_3 : checkR3BitSlice16 522 539 1 4 false 5 5 true 12582912 16777218 10 = true := by decide +kernel
private theorem vb3_522_539_01 : ValidBucketSlice3 522 539 1 4 false 5 5 true 0 16777218 := (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_01_0) (checkR3BitSlice16_sound tab_522_539 c3_522_539_01_1)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_01_2) (checkR3BitSlice16_sound tab_522_539 c3_522_539_01_3)))

private theorem c3_522_539_10_0 : checkR3BitSlice16 522 539 5 5 true 1 4 false 0 4194304 10 = true := by decide +kernel
private theorem c3_522_539_10_1 : checkR3BitSlice16 522 539 5 5 true 1 4 false 4194304 8388608 10 = true := by decide +kernel
private theorem c3_522_539_10_2 : checkR3BitSlice16 522 539 5 5 true 1 4 false 8388608 12582912 10 = true := by decide +kernel
private theorem c3_522_539_10_3 : checkR3BitSlice16 522 539 5 5 true 1 4 false 12582912 16777218 10 = true := by decide +kernel
private theorem vb3_522_539_10 : ValidBucketSlice3 522 539 5 5 true 1 4 false 0 16777218 := (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_10_0) (checkR3BitSlice16_sound tab_522_539 c3_522_539_10_1)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_10_2) (checkR3BitSlice16_sound tab_522_539 c3_522_539_10_3)))

private theorem c3_522_539_11_0 : checkR3BitSlice16 522 539 5 5 true 5 5 true 0 8388608 10 = true := by decide +kernel
private theorem c3_522_539_11_1 : checkR3BitSlice16 522 539 5 5 true 5 5 true 8388608 16777216 10 = true := by decide +kernel
private theorem c3_522_539_11_2 : checkR3BitSlice16 522 539 5 5 true 5 5 true 16777216 25165824 10 = true := by decide +kernel
private theorem c3_522_539_11_3 : checkR3BitSlice16 522 539 5 5 true 5 5 true 25165824 33554432 10 = true := by decide +kernel
private theorem c3_522_539_11_4 : checkR3BitSlice16 522 539 5 5 true 5 5 true 33554432 41943040 10 = true := by decide +kernel
private theorem c3_522_539_11_5 : checkR3BitSlice16 522 539 5 5 true 5 5 true 41943040 50331648 10 = true := by decide +kernel
private theorem c3_522_539_11_6 : checkR3BitSlice16 522 539 5 5 true 5 5 true 50331648 58720256 10 = true := by decide +kernel
private theorem c3_522_539_11_7 : checkR3BitSlice16 522 539 5 5 true 5 5 true 58720256 67108864 10 = true := by decide +kernel
private theorem c3_522_539_11_8 : checkR3BitSlice16 522 539 5 5 true 5 5 true 67108864 75497472 10 = true := by decide +kernel
private theorem c3_522_539_11_9 : checkR3BitSlice16 522 539 5 5 true 5 5 true 75497472 83886080 10 = true := by decide +kernel
private theorem c3_522_539_11_10 : checkR3BitSlice16 522 539 5 5 true 5 5 true 83886080 92274688 10 = true := by decide +kernel
private theorem c3_522_539_11_11 : checkR3BitSlice16 522 539 5 5 true 5 5 true 92274688 100663296 10 = true := by decide +kernel
private theorem c3_522_539_11_12 : checkR3BitSlice16 522 539 5 5 true 5 5 true 100663296 109051904 10 = true := by decide +kernel
private theorem c3_522_539_11_13 : checkR3BitSlice16 522 539 5 5 true 5 5 true 109051904 117440512 10 = true := by decide +kernel
private theorem c3_522_539_11_14 : checkR3BitSlice16 522 539 5 5 true 5 5 true 117440512 125829120 10 = true := by decide +kernel
private theorem c3_522_539_11_15 : checkR3BitSlice16 522 539 5 5 true 5 5 true 125829120 134217728 10 = true := by decide +kernel
private theorem c3_522_539_11_16 : checkR3BitSlice16 522 539 5 5 true 5 5 true 134217728 142606336 10 = true := by decide +kernel
private theorem c3_522_539_11_17 : checkR3BitSlice16 522 539 5 5 true 5 5 true 142606336 150994944 10 = true := by decide +kernel
private theorem c3_522_539_11_18 : checkR3BitSlice16 522 539 5 5 true 5 5 true 150994944 159383552 10 = true := by decide +kernel
private theorem c3_522_539_11_19 : checkR3BitSlice16 522 539 5 5 true 5 5 true 159383552 167772160 10 = true := by decide +kernel
private theorem c3_522_539_11_20 : checkR3BitSlice16 522 539 5 5 true 5 5 true 167772160 176160768 10 = true := by decide +kernel
private theorem c3_522_539_11_21 : checkR3BitSlice16 522 539 5 5 true 5 5 true 176160768 184549376 10 = true := by decide +kernel
private theorem c3_522_539_11_22 : checkR3BitSlice16 522 539 5 5 true 5 5 true 184549376 192937984 10 = true := by decide +kernel
private theorem c3_522_539_11_23 : checkR3BitSlice16 522 539 5 5 true 5 5 true 192937984 201326592 10 = true := by decide +kernel
private theorem c3_522_539_11_24 : checkR3BitSlice16 522 539 5 5 true 5 5 true 201326592 209715200 10 = true := by decide +kernel
private theorem c3_522_539_11_25 : checkR3BitSlice16 522 539 5 5 true 5 5 true 209715200 218103808 10 = true := by decide +kernel
private theorem c3_522_539_11_26 : checkR3BitSlice16 522 539 5 5 true 5 5 true 218103808 226492416 10 = true := by decide +kernel
private theorem c3_522_539_11_27 : checkR3BitSlice16 522 539 5 5 true 5 5 true 226492416 234881024 10 = true := by decide +kernel
private theorem c3_522_539_11_28 : checkR3BitSlice16 522 539 5 5 true 5 5 true 234881024 243269632 10 = true := by decide +kernel
private theorem c3_522_539_11_29 : checkR3BitSlice16 522 539 5 5 true 5 5 true 243269632 251658240 10 = true := by decide +kernel
private theorem c3_522_539_11_30 : checkR3BitSlice16 522 539 5 5 true 5 5 true 251658240 260046848 10 = true := by decide +kernel
private theorem c3_522_539_11_31 : checkR3BitSlice16 522 539 5 5 true 5 5 true 260046848 268435458 10 = true := by decide +kernel
private theorem vb3_522_539_11 : ValidBucketSlice3 522 539 5 5 true 5 5 true 0 268435458 := (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_0) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_1)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_2) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_3))) (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_4) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_5)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_6) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_7)))) (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_8) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_9)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_10) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_11))) (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_12) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_13)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_14) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_15))))) (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_16) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_17)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_18) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_19))) (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_20) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_21)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_22) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_23)))) (validBucketSlice3_join (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_24) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_25)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_26) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_27))) (validBucketSlice3_join (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_28) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_29)) (validBucketSlice3_join (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_30) (checkR3BitSlice16_sound tab_522_539 c3_522_539_11_31))))))

theorem riseCap_3_522_539 : RiseCap.Valid 3 522 539 :=
  validBuckets3_to_valid (H := 5) (by decide) vb3_522_539_00 vb3_522_539_01 vb3_522_539_10 vb3_522_539_11

end Collatz.RiseCapsShortR3b
