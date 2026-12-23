import Collatz.RiseCapsShort.ChainC106

/-!
# Zero-Mathlib Kernel Certificate `ChainC107` (R2 (11665,11686) part 3/6 (1944 steps))
-/

namespace Collatz.RiseCapsShort.ChainC107

open Collatz.RiseCapsKernel

private theorem c2_11665_p3_3888_4188 : checkR2Fast28Range 11665 11686 3888 4188 = true := by decide +kernel
private theorem c2_11665_p3_4188_4488 : checkR2Fast28Range 11665 11686 4188 4488 = true := by decide +kernel
private theorem c2_11665_p3_4488_4788 : checkR2Fast28Range 11665 11686 4488 4788 = true := by decide +kernel
private theorem c2_11665_p3_4788_5088 : checkR2Fast28Range 11665 11686 4788 5088 = true := by decide +kernel
private theorem c2_11665_p3_5088_5388 : checkR2Fast28Range 11665 11686 5088 5388 = true := by decide +kernel
private theorem c2_11665_p3_5388_5688 : checkR2Fast28Range 11665 11686 5388 5688 = true := by decide +kernel
private theorem c2_11665_p3_5688_5832 : checkR2Fast28Range 11665 11686 5688 5832 = true := by decide +kernel
theorem cert_r2_11665_p3 : CertRange2 11665 11686 3888 5832 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p3_3888_4188) (CertRange2.join (CertRange2.leaf c2_11665_p3_4188_4488) (CertRange2.leaf c2_11665_p3_4488_4788))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p3_4788_5088) (CertRange2.leaf c2_11665_p3_5088_5388)) (CertRange2.join (CertRange2.leaf c2_11665_p3_5388_5688) (CertRange2.leaf c2_11665_p3_5688_5832))))

end Collatz.RiseCapsShort.ChainC107
