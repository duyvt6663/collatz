import Collatz.RiseCapsShort.ChainC029

/-!
# Zero-Mathlib Kernel Certificate `ChainC030` (Legacy R3 (79,88) Base 00/01/10)
-/

namespace Collatz.RiseCapsShort.ChainC030

open Collatz.RiseCapsKernel

private theorem cleg3_79_00 : checkR3BucketSlice 79 88 1 4 false 1 4 false 0 4098 = true := by decide +kernel
theorem cert_leg3_79_00 : CertLegacySlice3 79 88 1 4 false 1 4 false 0 4098 := CertLegacySlice3.leaf cleg3_79_00

private theorem cleg3_79_01 : checkR3BucketSlice 79 88 1 4 false 5 5 true 0 65538 = true := by decide +kernel
theorem cert_leg3_79_01 : CertLegacySlice3 79 88 1 4 false 5 5 true 0 65538 := CertLegacySlice3.leaf cleg3_79_01

private theorem cleg3_79_10 : checkR3BucketSlice 79 88 5 5 true 1 4 false 0 65538 = true := by decide +kernel
theorem cert_leg3_79_10 : CertLegacySlice3 79 88 5 5 true 1 4 false 0 65538 := CertLegacySlice3.leaf cleg3_79_10

end Collatz.RiseCapsShort.ChainC030
