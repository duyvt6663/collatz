import Collatz.RiseCapsShort.ChainA035

/-!
# Zero-Mathlib Kernel Certificate `ChainA036` (Legacy R3 (79,88) 11 part 4/4)
-/

namespace Collatz.RiseCapsShort.ChainA036

open Collatz.RiseCapsKernel

private theorem cleg3_79_11_6 : checkR3BucketSlice 79 88 5 5 true 5 5 true 786432 917504 = true := by decide +kernel
private theorem cleg3_79_11_7 : checkR3BucketSlice 79 88 5 5 true 5 5 true 917504 1048578 = true := by decide +kernel
theorem cert_leg3_79_11_p3 : CertLegacySlice3 79 88 5 5 true 5 5 true 786432 1048578 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_79_11_6) (CertLegacySlice3.leaf cleg3_79_11_7)

end Collatz.RiseCapsShort.ChainA036
