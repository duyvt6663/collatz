import Collatz.RiseCapsShort.ChainB024

/-!
# Zero-Mathlib Kernel Certificate `ChainB025` (Legacy R2 (2164,2174) part 4/5)
-/

namespace Collatz.RiseCapsShort.ChainB025

open Collatz.RiseCapsKernel

private theorem c2_leg_2164_p4_1298_1448 : checkR2Range 2164 2174 1298 1448 = true := by decide +kernel
private theorem c2_leg_2164_p4_1448_1598 : checkR2Range 2164 2174 1448 1598 = true := by decide +kernel
private theorem c2_leg_2164_p4_1598_1731 : checkR2Range 2164 2174 1598 1731 = true := by decide +kernel
theorem cert_r2_leg_2164_p4 : CertLegacyR2 2164 2174 1298 1731 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p4_1298_1448) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p4_1448_1598) (CertLegacyR2.leaf c2_leg_2164_p4_1598_1731)))

end Collatz.RiseCapsShort.ChainB025
