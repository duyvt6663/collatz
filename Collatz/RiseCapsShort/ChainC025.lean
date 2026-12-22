import Collatz.RiseCapsShort.ChainC024

/-!
# Zero-Mathlib Kernel Certificate `ChainC025` (Legacy R2 (2164,2174) part 3/5)
-/

namespace Collatz.RiseCapsShort.ChainC025

open Collatz.RiseCapsKernel

private theorem c2_leg_2164_p3_866_1016 : checkR2Range 2164 2174 866 1016 = true := by decide +kernel
private theorem c2_leg_2164_p3_1016_1166 : checkR2Range 2164 2174 1016 1166 = true := by decide +kernel
private theorem c2_leg_2164_p3_1166_1298 : checkR2Range 2164 2174 1166 1298 = true := by decide +kernel
theorem cert_r2_leg_2164_p3 : CertLegacyR2 2164 2174 866 1298 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p3_866_1016) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_2164_p3_1016_1166) (CertLegacyR2.leaf c2_leg_2164_p3_1166_1298)))

end Collatz.RiseCapsShort.ChainC025
