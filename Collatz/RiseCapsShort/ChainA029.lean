import Collatz.RiseCapsShort.ChainA028

/-!
# Zero-Mathlib Kernel Certificate `ChainA029` (Legacy R3 (49,60) Base 00/01/10)
-/

namespace Collatz.RiseCapsShort.ChainA029

open Collatz.RiseCapsKernel

private theorem cleg3_49_00 : checkR3BucketSlice 49 60 1 4 false 1 4 false 0 16386 = true := by decide +kernel
theorem cert_leg3_49_00 : CertLegacySlice3 49 60 1 4 false 1 4 false 0 16386 := CertLegacySlice3.leaf cleg3_49_00

private theorem cleg3_49_01 : checkR3BucketSlice 49 60 1 4 false 5 5 true 0 262146 = true := by decide +kernel
theorem cert_leg3_49_01 : CertLegacySlice3 49 60 1 4 false 5 5 true 0 262146 := CertLegacySlice3.leaf cleg3_49_01

private theorem cleg3_49_10 : checkR3BucketSlice 49 60 5 5 true 1 4 false 0 262146 = true := by decide +kernel
theorem cert_leg3_49_10 : CertLegacySlice3 49 60 5 5 true 1 4 false 0 262146 := CertLegacySlice3.leaf cleg3_49_10

end Collatz.RiseCapsShort.ChainA029
