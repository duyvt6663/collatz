import Collatz.RiseCapsShort.ChainB033

/-!
# Zero-Mathlib Kernel Certificate `ChainB034` (Legacy R3 (49,60) 11 part 3/4)
-/

namespace Collatz.RiseCapsShort.ChainB034

open Collatz.RiseCapsKernel

private theorem cleg3_49_11_4 : checkR3BucketSlice 49 60 5 5 true 5 5 true 2097152 2621440 = true := by decide +kernel
private theorem cleg3_49_11_5 : checkR3BucketSlice 49 60 5 5 true 5 5 true 2621440 3145728 = true := by decide +kernel
theorem cert_leg3_49_11_p2 : CertLegacySlice3 49 60 5 5 true 5 5 true 2097152 3145728 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_49_11_4) (CertLegacySlice3.leaf cleg3_49_11_5)

end Collatz.RiseCapsShort.ChainB034
