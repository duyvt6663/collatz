import Collatz.RiseCapsShort.ChainB028

/-!
# Zero-Mathlib Kernel Certificate `ChainB029` (Legacy R3 (36,47) Base 00/01/10)
-/

namespace Collatz.RiseCapsShort.ChainB029

open Collatz.RiseCapsKernel

private theorem cleg3_36_00 : checkR3BucketSlice 36 47 1 4 false 1 4 false 0 16386 = true := by decide +kernel
theorem cert_leg3_36_00 : CertLegacySlice3 36 47 1 4 false 1 4 false 0 16386 := CertLegacySlice3.leaf cleg3_36_00

private theorem cleg3_36_01 : checkR3BucketSlice 36 47 1 4 false 5 5 true 0 262146 = true := by decide +kernel
theorem cert_leg3_36_01 : CertLegacySlice3 36 47 1 4 false 5 5 true 0 262146 := CertLegacySlice3.leaf cleg3_36_01

private theorem cleg3_36_10 : checkR3BucketSlice 36 47 5 5 true 1 4 false 0 262146 = true := by decide +kernel
theorem cert_leg3_36_10 : CertLegacySlice3 36 47 5 5 true 1 4 false 0 262146 := CertLegacySlice3.leaf cleg3_36_10

end Collatz.RiseCapsShort.ChainB029
