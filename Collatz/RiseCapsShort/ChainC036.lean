import Collatz.RiseCapsShort.ChainC035

/-!
# Zero-Mathlib Kernel Certificate `ChainC036` (Legacy R3 (86,95) 11 part 2/4)
-/

namespace Collatz.RiseCapsShort.ChainC036

open Collatz.RiseCapsKernel

private theorem cleg3_86_11_2 : checkR3BucketSlice 86 95 5 5 true 5 5 true 262144 393216 = true := by decide +kernel
private theorem cleg3_86_11_3 : checkR3BucketSlice 86 95 5 5 true 5 5 true 393216 524288 = true := by decide +kernel
theorem cert_leg3_86_11_p1 : CertLegacySlice3 86 95 5 5 true 5 5 true 262144 524288 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_86_11_2) (CertLegacySlice3.leaf cleg3_86_11_3)

end Collatz.RiseCapsShort.ChainC036
