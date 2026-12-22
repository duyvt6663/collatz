import Collatz.RiseCapsShort.ChainA033

/-!
# Zero-Mathlib Kernel Certificate `ChainA034` (Legacy R3 (49,60) 11 part 2/4)
-/

namespace Collatz.RiseCapsShort.ChainA034

open Collatz.RiseCapsKernel

private theorem cleg3_49_11_2 : checkR3BucketSlice 49 60 5 5 true 5 5 true 1048576 1572864 = true := by decide +kernel
private theorem cleg3_49_11_3 : checkR3BucketSlice 49 60 5 5 true 5 5 true 1572864 2097152 = true := by decide +kernel
theorem cert_leg3_49_11_p1 : CertLegacySlice3 49 60 5 5 true 5 5 true 1048576 2097152 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_49_11_2) (CertLegacySlice3.leaf cleg3_49_11_3)

end Collatz.RiseCapsShort.ChainA034
