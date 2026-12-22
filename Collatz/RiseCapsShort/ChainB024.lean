import Collatz.RiseCapsShort.ChainB023

/-!
# Zero-Mathlib Kernel Certificate `ChainB024` (Legacy R2 (2164,2174) part 1/5)
-/

namespace Collatz.RiseCapsShort.ChainB024

open Collatz.RiseCapsKernel

private theorem c2_leg_2164_p1_0_150 : checkR2Range 2164 2174 0 150 = true := by decide +kernel
private theorem c2_leg_2164_p1_150_300 : checkR2Range 2164 2174 150 300 = true := by decide +kernel
private theorem c2_leg_2164_p1_300_433 : checkR2Range 2164 2174 300 433 = true := by decide +kernel
theorem cert_r2_leg_2164_p1 : CertLegacyR2 2164 2174 0 433 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p1_0_150) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p1_150_300) (CertLegacyR2.leaf c2_leg_2164_p1_300_433)))

end Collatz.RiseCapsShort.ChainB024
