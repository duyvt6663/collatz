import Collatz.RiseCapsShort.ChainC026

/-!
# Zero-Mathlib Kernel Certificate `ChainC027` (Legacy R2 (3485,3494) part 4/8)
-/

namespace Collatz.RiseCapsShort.ChainC027

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p4_1307_1457 : checkR2Range 3485 3494 1307 1457 = true := by decide +kernel
private theorem c2_leg_3485_p4_1457_1607 : checkR2Range 3485 3494 1457 1607 = true := by decide +kernel
private theorem c2_leg_3485_p4_1607_1742 : checkR2Range 3485 3494 1607 1742 = true := by decide +kernel
theorem cert_r2_leg_3485_p4 : CertLegacyR2 3485 3494 1307 1742 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p4_1307_1457) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p4_1457_1607) (CertLegacyR2.leaf c2_leg_3485_p4_1607_1742)))

end Collatz.RiseCapsShort.ChainC027
