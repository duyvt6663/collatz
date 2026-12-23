import Collatz.RiseCapsShort.ChainC107

/-!
# Zero-Mathlib Kernel Certificate `ChainC108` (R2 (1900,1915) part 1/1 (1900 steps))
-/

namespace Collatz.RiseCapsShort.ChainC108

open Collatz.RiseCapsKernel

private theorem c2_1900_p1_0_300 : checkR2Fast28Range 1900 1915 0 300 = true := by decide +kernel
private theorem c2_1900_p1_300_600 : checkR2Fast28Range 1900 1915 300 600 = true := by decide +kernel
private theorem c2_1900_p1_600_900 : checkR2Fast28Range 1900 1915 600 900 = true := by decide +kernel
private theorem c2_1900_p1_900_1200 : checkR2Fast28Range 1900 1915 900 1200 = true := by decide +kernel
private theorem c2_1900_p1_1200_1500 : checkR2Fast28Range 1900 1915 1200 1500 = true := by decide +kernel
private theorem c2_1900_p1_1500_1800 : checkR2Fast28Range 1900 1915 1500 1800 = true := by decide +kernel
private theorem c2_1900_p1_1800_1900 : checkR2Fast28Range 1900 1915 1800 1900 = true := by decide +kernel
theorem cert_r2_1900_p1 : CertRange2 1900 1915 0 1900 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_1900_p1_0_300) (CertRange2.join (CertRange2.leaf c2_1900_p1_300_600) (CertRange2.leaf c2_1900_p1_600_900))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_1900_p1_900_1200) (CertRange2.leaf c2_1900_p1_1200_1500)) (CertRange2.join (CertRange2.leaf c2_1900_p1_1500_1800) (CertRange2.leaf c2_1900_p1_1800_1900))))

end Collatz.RiseCapsShort.ChainC108
