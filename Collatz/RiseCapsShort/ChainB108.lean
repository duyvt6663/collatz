import Collatz.RiseCapsShort.ChainB107

/-!
# Zero-Mathlib Kernel Certificate `ChainB108` (R2 (11665,11686) part 6/6 (1944 steps))
-/

namespace Collatz.RiseCapsShort.ChainB108

open Collatz.RiseCapsKernel

private theorem c2_11665_p6_9721_10021 : checkR2Fast28Range 11665 11686 9721 10021 = true := by decide +kernel
private theorem c2_11665_p6_10021_10321 : checkR2Fast28Range 11665 11686 10021 10321 = true := by decide +kernel
private theorem c2_11665_p6_10321_10621 : checkR2Fast28Range 11665 11686 10321 10621 = true := by decide +kernel
private theorem c2_11665_p6_10621_10921 : checkR2Fast28Range 11665 11686 10621 10921 = true := by decide +kernel
private theorem c2_11665_p6_10921_11221 : checkR2Fast28Range 11665 11686 10921 11221 = true := by decide +kernel
private theorem c2_11665_p6_11221_11521 : checkR2Fast28Range 11665 11686 11221 11521 = true := by decide +kernel
private theorem c2_11665_p6_11521_11665 : checkR2Fast28Range 11665 11686 11521 11665 = true := by decide +kernel
theorem cert_r2_11665_p6 : CertRange2 11665 11686 9721 11665 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p6_9721_10021) (CertRange2.join (CertRange2.leaf c2_11665_p6_10021_10321) (CertRange2.leaf c2_11665_p6_10321_10621))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p6_10621_10921) (CertRange2.leaf c2_11665_p6_10921_11221)) (CertRange2.join (CertRange2.leaf c2_11665_p6_11221_11521) (CertRange2.leaf c2_11665_p6_11521_11665))))

end Collatz.RiseCapsShort.ChainB108
