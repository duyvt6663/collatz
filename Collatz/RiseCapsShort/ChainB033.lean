import Collatz.RiseCapsShort.ChainB032

/-!
# Zero-Mathlib Kernel Certificate `ChainB033` (Legacy R3 (36,47) 11 part 4/4)
-/

namespace Collatz.RiseCapsShort.ChainB033

open Collatz.RiseCapsKernel

private theorem cleg3_36_11_6 : checkR3BucketSlice 36 47 5 5 true 5 5 true 3145728 3670016 = true := by decide +kernel
private theorem cleg3_36_11_7 : checkR3BucketSlice 36 47 5 5 true 5 5 true 3670016 4194306 = true := by decide +kernel
theorem cert_leg3_36_11_p3 : CertLegacySlice3 36 47 5 5 true 5 5 true 3145728 4194306 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_36_11_6) (CertLegacySlice3.leaf cleg3_36_11_7)

end Collatz.RiseCapsShort.ChainB033
