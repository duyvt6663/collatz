import Collatz.RiseCapsShort.ChainB084

/-!
# Zero-Mathlib Kernel Certificate `ChainB085` (R2 (11665,11686) part 1/4 (2916 steps))
-/

namespace Collatz.RiseCapsShort.ChainB085

open Collatz.RiseCapsKernel

private theorem c2_11665_p1_0_300 : checkR2Fast28Range 11665 11686 0 300 = true := by decide +kernel
private theorem c2_11665_p1_300_600 : checkR2Fast28Range 11665 11686 300 600 = true := by decide +kernel
private theorem c2_11665_p1_600_900 : checkR2Fast28Range 11665 11686 600 900 = true := by decide +kernel
private theorem c2_11665_p1_900_1200 : checkR2Fast28Range 11665 11686 900 1200 = true := by decide +kernel
private theorem c2_11665_p1_1200_1500 : checkR2Fast28Range 11665 11686 1200 1500 = true := by decide +kernel
private theorem c2_11665_p1_1500_1800 : checkR2Fast28Range 11665 11686 1500 1800 = true := by decide +kernel
private theorem c2_11665_p1_1800_2100 : checkR2Fast28Range 11665 11686 1800 2100 = true := by decide +kernel
private theorem c2_11665_p1_2100_2400 : checkR2Fast28Range 11665 11686 2100 2400 = true := by decide +kernel
private theorem c2_11665_p1_2400_2700 : checkR2Fast28Range 11665 11686 2400 2700 = true := by decide +kernel
private theorem c2_11665_p1_2700_2916 : checkR2Fast28Range 11665 11686 2700 2916 = true := by decide +kernel
theorem cert_r2_11665_p1 : CertRange2 11665 11686 0 2916 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p1_0_300) (CertRange2.leaf c2_11665_p1_300_600)) (CertRange2.join (CertRange2.leaf c2_11665_p1_600_900) (CertRange2.join (CertRange2.leaf c2_11665_p1_900_1200) (CertRange2.leaf c2_11665_p1_1200_1500)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p1_1500_1800) (CertRange2.leaf c2_11665_p1_1800_2100)) (CertRange2.join (CertRange2.leaf c2_11665_p1_2100_2400) (CertRange2.join (CertRange2.leaf c2_11665_p1_2400_2700) (CertRange2.leaf c2_11665_p1_2700_2916)))))

end Collatz.RiseCapsShort.ChainB085
