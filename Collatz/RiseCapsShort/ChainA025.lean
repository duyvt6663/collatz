import Collatz.RiseCapsShort.ChainA024

/-!
# Zero-Mathlib Kernel Certificate `ChainA025` (Legacy R2 (2164,2174) part 5/5)
-/

namespace Collatz.RiseCapsShort.ChainA025

open Collatz.RiseCapsKernel

private theorem c2_leg_2164_p5_1731_1881 : checkR2Range 2164 2174 1731 1881 = true := by decide +kernel
private theorem c2_leg_2164_p5_1881_2031 : checkR2Range 2164 2174 1881 2031 = true := by decide +kernel
private theorem c2_leg_2164_p5_2031_2164 : checkR2Range 2164 2174 2031 2164 = true := by decide +kernel
theorem cert_r2_leg_2164_p5 : CertLegacyR2 2164 2174 1731 2164 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p5_1731_1881) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p5_1881_2031) (CertLegacyR2.leaf c2_leg_2164_p5_2031_2164)))

end Collatz.RiseCapsShort.ChainA025
