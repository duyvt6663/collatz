import Collatz.RiseCapsShort.ChainC034

/-!
# Zero-Mathlib Kernel Certificate `ChainC035` (Legacy R3 (79,88) 11 part 3/4)
-/

namespace Collatz.RiseCapsShort.ChainC035

open Collatz.RiseCapsKernel

private theorem cleg3_79_11_4 : checkR3BucketSlice 79 88 5 5 true 5 5 true 524288 655360 = true := by decide +kernel
private theorem cleg3_79_11_5 : checkR3BucketSlice 79 88 5 5 true 5 5 true 655360 786432 = true := by decide +kernel
theorem cert_leg3_79_11_p2 : CertLegacySlice3 79 88 5 5 true 5 5 true 524288 786432 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_79_11_4) (CertLegacySlice3.leaf cleg3_79_11_5)

end Collatz.RiseCapsShort.ChainC035
