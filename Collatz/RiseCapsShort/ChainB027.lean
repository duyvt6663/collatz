import Collatz.RiseCapsShort.ChainB026

/-!
# Zero-Mathlib Kernel Certificate `ChainB027` (Legacy R2 (3485,3494) part 5/8)
-/

namespace Collatz.RiseCapsShort.ChainB027

open Collatz.RiseCapsKernel

private theorem c2_leg_3485_p5_1742_1892 : checkR2Range 3485 3494 1742 1892 = true := by decide +kernel
private theorem c2_leg_3485_p5_1892_2042 : checkR2Range 3485 3494 1892 2042 = true := by decide +kernel
private theorem c2_leg_3485_p5_2042_2178 : checkR2Range 3485 3494 2042 2178 = true := by decide +kernel
theorem cert_r2_leg_3485_p5 : CertLegacyR2 3485 3494 1742 2178 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p5_1742_1892) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_3485_p5_1892_2042) (CertLegacyR2.leaf c2_leg_3485_p5_2042_2178)))

end Collatz.RiseCapsShort.ChainB027
