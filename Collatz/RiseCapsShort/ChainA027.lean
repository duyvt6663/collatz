import Collatz.RiseCapsShort.ChainA026

/-!
# Zero-Mathlib Kernel Certificate `ChainA027` (Legacy R2 (3485,3494) part 6/8)
-/

namespace Collatz.RiseCapsShort.ChainA027

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p6_2178_2328 : checkR2Range 3485 3494 2178 2328 = true := by decide +kernel
private theorem c2_leg_3485_p6_2328_2478 : checkR2Range 3485 3494 2328 2478 = true := by decide +kernel
private theorem c2_leg_3485_p6_2478_2614 : checkR2Range 3485 3494 2478 2614 = true := by decide +kernel
theorem cert_r2_leg_3485_p6 : CertLegacyR2 3485 3494 2178 2614 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p6_2178_2328) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p6_2328_2478) (CertLegacyR2.leaf c2_leg_3485_p6_2478_2614)))

end Collatz.RiseCapsShort.ChainA027
