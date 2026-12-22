import Collatz.RiseCapsShort.ChainB098

/-!
# Zero-Mathlib Kernel Certificate `ChainB099` (R2 (14558,14573) part 6/7 (2079 steps))
-/

namespace Collatz.RiseCapsShort.ChainB099

open Collatz.RiseCapsKernel

private theorem c2_14558_p6_10399_10660 : checkR2Fast28Range 14558 14573 10399 10660 = true := by decide +kernel
private theorem c2_14558_p6_10660_10921 : checkR2Fast28Range 14558 14573 10660 10921 = true := by decide +kernel
private theorem c2_14558_p6_10921_11182 : checkR2Fast28Range 14558 14573 10921 11182 = true := by decide +kernel
private theorem c2_14558_p6_11182_11443 : checkR2Fast28Range 14558 14573 11182 11443 = true := by decide +kernel
private theorem c2_14558_p6_11443_11704 : checkR2Fast28Range 14558 14573 11443 11704 = true := by decide +kernel
private theorem c2_14558_p6_11704_11965 : checkR2Fast28Range 14558 14573 11704 11965 = true := by decide +kernel
private theorem c2_14558_p6_11965_12226 : checkR2Fast28Range 14558 14573 11965 12226 = true := by decide +kernel
private theorem c2_14558_p6_12226_12478 : checkR2Fast28Range 14558 14573 12226 12478 = true := by decide +kernel
theorem cert_r2_14558_p6 : CertRange2 14558 14573 10399 12478 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p6_10399_10660) (CertRange2.leaf c2_14558_p6_10660_10921)) (CertRange2.join (CertRange2.leaf c2_14558_p6_10921_11182) (CertRange2.leaf c2_14558_p6_11182_11443))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p6_11443_11704) (CertRange2.leaf c2_14558_p6_11704_11965)) (CertRange2.join (CertRange2.leaf c2_14558_p6_11965_12226) (CertRange2.leaf c2_14558_p6_12226_12478))))

end Collatz.RiseCapsShort.ChainB099
