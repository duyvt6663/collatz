import Collatz.RiseCapsShort.ChainC025

/-!
# Zero-Mathlib Kernel Certificate `ChainC026` (Legacy R2 (3485,3494) part 1/8)
-/

namespace Collatz.RiseCapsShort.ChainC026

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p1_0_150 : checkR2Range 3485 3494 0 150 = true := by decide +kernel
private theorem c2_leg_3485_p1_150_300 : checkR2Range 3485 3494 150 300 = true := by decide +kernel
private theorem c2_leg_3485_p1_300_436 : checkR2Range 3485 3494 300 436 = true := by decide +kernel
theorem cert_r2_leg_3485_p1 : CertLegacyR2 3485 3494 0 436 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p1_0_150) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p1_150_300) (CertLegacyR2.leaf c2_leg_3485_p1_300_436)))

end Collatz.RiseCapsShort.ChainC026
