import Collatz.RiseCapsShort.ChainA023

/-!
# Zero-Mathlib Kernel Certificate `ChainA024` (Legacy R2 (2164,2174) part 2/5)
-/

namespace Collatz.RiseCapsShort.ChainA024

open Collatz.RiseCapsKernel

private theorem c2_leg_2164_p2_433_583 : checkR2Range 2164 2174 433 583 = true := by decide +kernel
private theorem c2_leg_2164_p2_583_733 : checkR2Range 2164 2174 583 733 = true := by decide +kernel
private theorem c2_leg_2164_p2_733_866 : checkR2Range 2164 2174 733 866 = true := by decide +kernel
theorem cert_r2_leg_2164_p2 : CertLegacyR2 2164 2174 433 866 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p2_433_583) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p2_583_733) (CertLegacyR2.leaf c2_leg_2164_p2_733_866)))

end Collatz.RiseCapsShort.ChainA024
