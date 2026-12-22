import Collatz.RiseCapsShort.ChainA089

/-!
# Zero-Mathlib Kernel Certificate `ChainA090` (R2 (5613,5626) part 1/2 (2806 steps))
-/

namespace Collatz.RiseCapsShort.ChainA090

open Collatz.RiseCapsKernel

private theorem c2_5613_p1_0_300 : checkR2Fast28Range 5613 5626 0 300 = true := by decide +kernel
private theorem c2_5613_p1_300_600 : checkR2Fast28Range 5613 5626 300 600 = true := by decide +kernel
private theorem c2_5613_p1_600_900 : checkR2Fast28Range 5613 5626 600 900 = true := by decide +kernel
private theorem c2_5613_p1_900_1200 : checkR2Fast28Range 5613 5626 900 1200 = true := by decide +kernel
private theorem c2_5613_p1_1200_1500 : checkR2Fast28Range 5613 5626 1200 1500 = true := by decide +kernel
private theorem c2_5613_p1_1500_1800 : checkR2Fast28Range 5613 5626 1500 1800 = true := by decide +kernel
private theorem c2_5613_p1_1800_2100 : checkR2Fast28Range 5613 5626 1800 2100 = true := by decide +kernel
private theorem c2_5613_p1_2100_2400 : checkR2Fast28Range 5613 5626 2100 2400 = true := by decide +kernel
private theorem c2_5613_p1_2400_2700 : checkR2Fast28Range 5613 5626 2400 2700 = true := by decide +kernel
private theorem c2_5613_p1_2700_2806 : checkR2Fast28Range 5613 5626 2700 2806 = true := by decide +kernel
theorem cert_r2_5613_p1 : CertRange2 5613 5626 0 2806 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p1_0_300) (CertRange2.leaf c2_5613_p1_300_600)) (CertRange2.join (CertRange2.leaf c2_5613_p1_600_900) (CertRange2.join (CertRange2.leaf c2_5613_p1_900_1200) (CertRange2.leaf c2_5613_p1_1200_1500)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p1_1500_1800) (CertRange2.leaf c2_5613_p1_1800_2100)) (CertRange2.join (CertRange2.leaf c2_5613_p1_2100_2400) (CertRange2.join (CertRange2.leaf c2_5613_p1_2400_2700) (CertRange2.leaf c2_5613_p1_2700_2806)))))

end Collatz.RiseCapsShort.ChainA090
