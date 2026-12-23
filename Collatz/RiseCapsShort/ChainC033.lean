import Collatz.RiseCapsShort.ChainC032

/-!
# Zero-Mathlib Kernel Certificate `ChainC033` (Legacy R3 (49,60) 11 part 1/4)
-/

namespace Collatz.RiseCapsShort.ChainC033

open Collatz.RiseCapsKernel

private theorem cleg3_49_11_0 : checkR3BucketSlice 49 60 5 5 true 5 5 true 0 524288 = true := by decide +kernel
private theorem cleg3_49_11_1 : checkR3BucketSlice 49 60 5 5 true 5 5 true 524288 1048576 = true := by decide +kernel
theorem cert_leg3_49_11_p0 : CertLegacySlice3 49 60 5 5 true 5 5 true 0 1048576 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_49_11_0) (CertLegacySlice3.leaf cleg3_49_11_1)

end Collatz.RiseCapsShort.ChainC033
