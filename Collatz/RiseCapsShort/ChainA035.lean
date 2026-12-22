import Collatz.RiseCapsShort.ChainA034

/-!
# Zero-Mathlib Kernel Certificate `ChainA035` (Legacy R3 (79,88) 11 part 1/4)
-/

namespace Collatz.RiseCapsShort.ChainA035

open Collatz.RiseCapsKernel

private theorem cleg3_79_11_0 : checkR3BucketSlice 79 88 5 5 true 5 5 true 0 131072 = true := by decide +kernel
private theorem cleg3_79_11_1 : checkR3BucketSlice 79 88 5 5 true 5 5 true 131072 262144 = true := by decide +kernel
theorem cert_leg3_79_11_p0 : CertLegacySlice3 79 88 5 5 true 5 5 true 0 262144 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_79_11_0) (CertLegacySlice3.leaf cleg3_79_11_1)

end Collatz.RiseCapsShort.ChainA035
