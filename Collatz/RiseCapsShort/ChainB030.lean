import Collatz.RiseCapsShort.ChainB029

/-!
# Zero-Mathlib Kernel Certificate `ChainB030` (Legacy R3 (86,95) Base 00/01/10)
-/

namespace Collatz.RiseCapsShort.ChainB030

open Collatz.RiseCapsKernel

private theorem cleg3_86_00 : checkR3BucketSlice 86 95 1 4 false 1 4 false 0 4098 = true := by decide +kernel
theorem cert_leg3_86_00 : CertLegacySlice3 86 95 1 4 false 1 4 false 0 4098 := CertLegacySlice3.leaf cleg3_86_00

private theorem cleg3_86_01 : checkR3BucketSlice 86 95 1 4 false 5 5 true 0 65538 = true := by decide +kernel
theorem cert_leg3_86_01 : CertLegacySlice3 86 95 1 4 false 5 5 true 0 65538 := CertLegacySlice3.leaf cleg3_86_01

private theorem cleg3_86_10 : checkR3BucketSlice 86 95 5 5 true 1 4 false 0 65538 = true := by decide +kernel
theorem cert_leg3_86_10 : CertLegacySlice3 86 95 5 5 true 1 4 false 0 65538 := CertLegacySlice3.leaf cleg3_86_10

end Collatz.RiseCapsShort.ChainB030
