import Collatz.RiseCapsShort.ChainC036

/-!
# Zero-Mathlib Kernel Certificate `ChainC037` (R3 (122,135) full)
-/

namespace Collatz.RiseCapsShort.ChainC037

open Collatz.RiseCapsKernel

private theorem ctab_122_135_0 : checkTablesR3Fast28Range 122 135 0 122 = true := by decide +kernel
theorem cert_tab_122_135 : CertTables3 122 135 0 122 := (CertTables3.leaf ctab_122_135_0)

private theorem c3_122_135_00_0 : checkR3BitSlice16 122 135 1 4 false 1 4 false 0 65538 6 = true := by decide +kernel
theorem cert_sl3_122_135_00 : CertSlice3 122 135 1 4 false 1 4 false 0 65538 := (CertSlice3.leaf c3_122_135_00_0)

private theorem c3_122_135_01_0 : checkR3BitSlice16 122 135 1 4 false 5 5 true 0 1048578 7 = true := by decide +kernel
theorem cert_sl3_122_135_01 : CertSlice3 122 135 1 4 false 5 5 true 0 1048578 := (CertSlice3.leaf c3_122_135_01_0)

private theorem c3_122_135_10_0 : checkR3BitSlice16 122 135 5 5 true 1 4 false 0 1048578 7 = true := by decide +kernel
theorem cert_sl3_122_135_10 : CertSlice3 122 135 5 5 true 1 4 false 0 1048578 := (CertSlice3.leaf c3_122_135_10_0)

private theorem c3_122_135_11_0 : checkR3BitSlice16 122 135 5 5 true 5 5 true 0 8388608 8 = true := by decide +kernel
private theorem c3_122_135_11_1 : checkR3BitSlice16 122 135 5 5 true 5 5 true 8388608 16777218 8 = true := by decide +kernel
theorem cert_sl3_122_135_11 : CertSlice3 122 135 5 5 true 5 5 true 0 16777218 := (CertSlice3.join (CertSlice3.leaf c3_122_135_11_0) (CertSlice3.leaf c3_122_135_11_1))

end Collatz.RiseCapsShort.ChainC037
