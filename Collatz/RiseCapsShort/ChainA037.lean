import Collatz.RiseCapsShort.ChainA036

/-!
# Zero-Mathlib Kernel Certificate `ChainA037` (Legacy R3 (86,95) 11 part 3/4)
-/

namespace Collatz.RiseCapsShort.ChainA037

open Collatz.RiseCapsKernel

private theorem cleg3_86_11_4 : checkR3BucketSlice 86 95 5 5 true 5 5 true 524288 655360 = true := by decide +kernel
private theorem cleg3_86_11_5 : checkR3BucketSlice 86 95 5 5 true 5 5 true 655360 786432 = true := by decide +kernel
theorem cert_leg3_86_11_p2 : CertLegacySlice3 86 95 5 5 true 5 5 true 524288 786432 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_86_11_4) (CertLegacySlice3.leaf cleg3_86_11_5)

end Collatz.RiseCapsShort.ChainA037
