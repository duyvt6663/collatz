import Collatz.RiseCapsShort.ChainB025

/-!
# Zero-Mathlib Kernel Certificate `ChainB026` (Legacy R2 (3485,3494) part 2/8)
-/

namespace Collatz.RiseCapsShort.ChainB026

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p2_436_586 : checkR2Range 3485 3494 436 586 = true := by decide +kernel
private theorem c2_leg_3485_p2_586_736 : checkR2Range 3485 3494 586 736 = true := by decide +kernel
private theorem c2_leg_3485_p2_736_871 : checkR2Range 3485 3494 736 871 = true := by decide +kernel
theorem cert_r2_leg_3485_p2 : CertLegacyR2 3485 3494 436 871 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p2_436_586) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p2_586_736) (CertLegacyR2.leaf c2_leg_3485_p2_736_871)))

end Collatz.RiseCapsShort.ChainB026
