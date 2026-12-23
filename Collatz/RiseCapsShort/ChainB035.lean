import Collatz.RiseCapsShort.ChainB034

/-!
# Zero-Mathlib Kernel Certificate `ChainB035` (Legacy R3 (79,88) 11 part 2/4)
-/

namespace Collatz.RiseCapsShort.ChainB035

open Collatz.RiseCapsKernel

private theorem cleg3_79_11_2 : checkR3BucketSlice 79 88 5 5 true 5 5 true 262144 393216 = true := by decide +kernel
private theorem cleg3_79_11_3 : checkR3BucketSlice 79 88 5 5 true 5 5 true 393216 524288 = true := by decide +kernel
theorem cert_leg3_79_11_p1 : CertLegacySlice3 79 88 5 5 true 5 5 true 262144 524288 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_79_11_2) (CertLegacySlice3.leaf cleg3_79_11_3)

end Collatz.RiseCapsShort.ChainB035
