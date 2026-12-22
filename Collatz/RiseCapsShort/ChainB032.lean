import Collatz.RiseCapsShort.ChainB031

/-!
# Zero-Mathlib Kernel Certificate `ChainB032` (Legacy R3 (36,47) 11 part 2/4)
-/

namespace Collatz.RiseCapsShort.ChainB032

open Collatz.RiseCapsKernel

private theorem cleg3_36_11_2 : checkR3BucketSlice 36 47 5 5 true 5 5 true 1048576 1572864 = true := by decide +kernel
private theorem cleg3_36_11_3 : checkR3BucketSlice 36 47 5 5 true 5 5 true 1572864 2097152 = true := by decide +kernel
theorem cert_leg3_36_11_p1 : CertLegacySlice3 36 47 5 5 true 5 5 true 1048576 2097152 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_36_11_2) (CertLegacySlice3.leaf cleg3_36_11_3)

end Collatz.RiseCapsShort.ChainB032
