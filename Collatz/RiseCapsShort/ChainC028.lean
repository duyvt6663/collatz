import Collatz.RiseCapsShort.ChainC027

/-!
# Zero-Mathlib Kernel Certificate `ChainC028` (Legacy R2 (3485,3494) part 7/8)
-/

namespace Collatz.RiseCapsShort.ChainC028

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p7_2614_2764 : checkR2Range 3485 3494 2614 2764 = true := by decide +kernel
private theorem c2_leg_3485_p7_2764_2914 : checkR2Range 3485 3494 2764 2914 = true := by decide +kernel
private theorem c2_leg_3485_p7_2914_3049 : checkR2Range 3485 3494 2914 3049 = true := by decide +kernel
theorem cert_r2_leg_3485_p7 : CertLegacyR2 3485 3494 2614 3049 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p7_2614_2764) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p7_2764_2914) (CertLegacyR2.leaf c2_leg_3485_p7_2914_3049)))

end Collatz.RiseCapsShort.ChainC028
