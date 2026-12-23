import Collatz.RiseCapsShort.ChainA106

/-!
# Zero-Mathlib Kernel Certificate `ChainA107` (R2 (11665,11686) part 1/6 (1944 steps))
-/

namespace Collatz.RiseCapsShort.ChainA107

open Collatz.RiseCapsKernel

private theorem c2_11665_p1_0_300 : checkR2Fast28Range 11665 11686 0 300 = true := by decide +kernel
private theorem c2_11665_p1_300_600 : checkR2Fast28Range 11665 11686 300 600 = true := by decide +kernel
private theorem c2_11665_p1_600_900 : checkR2Fast28Range 11665 11686 600 900 = true := by decide +kernel
private theorem c2_11665_p1_900_1200 : checkR2Fast28Range 11665 11686 900 1200 = true := by decide +kernel
private theorem c2_11665_p1_1200_1500 : checkR2Fast28Range 11665 11686 1200 1500 = true := by decide +kernel
private theorem c2_11665_p1_1500_1800 : checkR2Fast28Range 11665 11686 1500 1800 = true := by decide +kernel
private theorem c2_11665_p1_1800_1944 : checkR2Fast28Range 11665 11686 1800 1944 = true := by decide +kernel
theorem cert_r2_11665_p1 : CertRange2 11665 11686 0 1944 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p1_0_300) (CertRange2.join (CertRange2.leaf c2_11665_p1_300_600) (CertRange2.leaf c2_11665_p1_600_900))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p1_900_1200) (CertRange2.leaf c2_11665_p1_1200_1500)) (CertRange2.join (CertRange2.leaf c2_11665_p1_1500_1800) (CertRange2.leaf c2_11665_p1_1800_1944))))

end Collatz.RiseCapsShort.ChainA107
