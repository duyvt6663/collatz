import Collatz.RiseCapsShort.ChainA032

/-!
# Zero-Mathlib Kernel Certificate `ChainA033` (Legacy R3 (36,47) 11 part 3/4)
-/

namespace Collatz.RiseCapsShort.ChainA033

open Collatz.RiseCapsKernel

private theorem cleg3_36_11_4 : checkR3BucketSlice 36 47 5 5 true 5 5 true 2097152 2621440 = true := by decide +kernel
private theorem cleg3_36_11_5 : checkR3BucketSlice 36 47 5 5 true 5 5 true 2621440 3145728 = true := by decide +kernel
theorem cert_leg3_36_11_p2 : CertLegacySlice3 36 47 5 5 true 5 5 true 2097152 3145728 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_36_11_4) (CertLegacySlice3.leaf cleg3_36_11_5)

end Collatz.RiseCapsShort.ChainA033
