import Collatz.RiseCapsShort.ChainA025

/-!
# Zero-Mathlib Kernel Certificate `ChainA026` (Legacy R2 (3485,3494) part 3/8)
-/

namespace Collatz.RiseCapsShort.ChainA026

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p3_871_1021 : checkR2Range 3485 3494 871 1021 = true := by decide +kernel
private theorem c2_leg_3485_p3_1021_1171 : checkR2Range 3485 3494 1021 1171 = true := by decide +kernel
private theorem c2_leg_3485_p3_1171_1307 : checkR2Range 3485 3494 1171 1307 = true := by decide +kernel
theorem cert_r2_leg_3485_p3 : CertLegacyR2 3485 3494 871 1307 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p3_871_1021) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p3_1021_1171) (CertLegacyR2.leaf c2_leg_3485_p3_1171_1307)))

end Collatz.RiseCapsShort.ChainA026
