import Collatz.RiseCapsShort.ChainB035

/-!
# Zero-Mathlib Kernel Certificate `ChainB036` (Legacy R3 (86,95) 11 part 1/4)
-/

namespace Collatz.RiseCapsShort.ChainB036

open Collatz.RiseCapsKernel

private theorem cleg3_86_11_0 : checkR3BucketSlice 86 95 5 5 true 5 5 true 0 131072 = true := by decide +kernel
private theorem cleg3_86_11_1 : checkR3BucketSlice 86 95 5 5 true 5 5 true 131072 262144 = true := by decide +kernel
theorem cert_leg3_86_11_p0 : CertLegacySlice3 86 95 5 5 true 5 5 true 0 262144 :=
  CertLegacySlice3.join (CertLegacySlice3.leaf cleg3_86_11_0) (CertLegacySlice3.leaf cleg3_86_11_1)

end Collatz.RiseCapsShort.ChainB036
