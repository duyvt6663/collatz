import Collatz.RiseCapsShort.ChainB036

/-!
# Zero-Mathlib Kernel Certificate `ChainB037` (Legacy R3 (86,95) 11 part 4/4)
-/

namespace Collatz.RiseCapsShort.ChainB037

open Collatz.RiseCapsKernel

private theorem cleg3_86_11_6 : checkR3BucketSlice 86 95 5 5 true 5 5 true 786432 917504 = true := by decide +kernel
private theorem cleg3_86_11_7 : checkR3BucketSlice 86 95 5 5 true 5 5 true 917504 1048578 = true := by decide +kernel
theorem cert_leg3_86_11_p3 : CertLegacySlice3 86 95 5 5 true 5 5 true 786432 1048578 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_86_11_6) (CertLegacySlice3.leaf cleg3_86_11_7)

end Collatz.RiseCapsShort.ChainB037
