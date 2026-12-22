import Collatz.RiseCapsShort.ChainC033

/-!
# Zero-Mathlib Kernel Certificate `ChainC034` (Legacy R3 (49,60) 11 part 4/4)
-/

namespace Collatz.RiseCapsShort.ChainC034

open Collatz.RiseCapsKernel

private theorem cleg3_49_11_6 : checkR3BucketSlice 49 60 5 5 true 5 5 true 3145728 3670016 = true := by decide +kernel
private theorem cleg3_49_11_7 : checkR3BucketSlice 49 60 5 5 true 5 5 true 3670016 4194306 = true := by decide +kernel
theorem cert_leg3_49_11_p3 : CertLegacySlice3 49 60 5 5 true 5 5 true 3145728 4194306 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_49_11_6) (CertLegacySlice3.leaf cleg3_49_11_7)

end Collatz.RiseCapsShort.ChainC034
