import Collatz.RiseCapsShort.ChainA031

/-!
# Zero-Mathlib Kernel Certificate `ChainA032` (Legacy R3 (36,47) 11 part 1/4)
-/

namespace Collatz.RiseCapsShort.ChainA032

open Collatz.RiseCapsKernel

private theorem cleg3_36_11_0 : checkR3BucketSlice 36 47 5 5 true 5 5 true 0 524288 = true := by decide +kernel
private theorem cleg3_36_11_1 : checkR3BucketSlice 36 47 5 5 true 5 5 true 524288 1048576 = true := by decide +kernel
theorem cert_leg3_36_11_p0 : CertLegacySlice3 36 47 5 5 true 5 5 true 0 1048576 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_36_11_0) (CertLegacySlice3.leaf cleg3_36_11_1)

end Collatz.RiseCapsShort.ChainA032
