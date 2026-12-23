import Collatz.RiseCapsShort.ChainB027

/-!
# Zero-Mathlib Kernel Certificate `ChainB028` (Legacy R2 (3485,3494) part 8/8)
-/

namespace Collatz.RiseCapsShort.ChainB028

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p8_3049_3199 : checkR2Range 3485 3494 3049 3199 = true := by decide +kernel
private theorem c2_leg_3485_p8_3199_3349 : checkR2Range 3485 3494 3199 3349 = true := by decide +kernel
private theorem c2_leg_3485_p8_3349_3485 : checkR2Range 3485 3494 3349 3485 = true := by decide +kernel
theorem cert_r2_leg_3485_p8 : CertLegacyR2 3485 3494 3049 3485 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p8_3049_3199) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p8_3199_3349) (CertLegacyR2.leaf c2_leg_3485_p8_3349_3485)))

end Collatz.RiseCapsShort.ChainB028
