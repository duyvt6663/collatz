import Collatz.RiseCapsShort.ChainA108

/-!
# Zero-Mathlib Kernel Certificate `ChainA109` (R2 (5613,5626) part 1/3 (1871 steps))
-/

namespace Collatz.RiseCapsShort.ChainA109

open Collatz.RiseCapsKernel

private theorem c2_5613_p1_0_300 : checkR2Fast28Range 5613 5626 0 300 = true := by decide +kernel
private theorem c2_5613_p1_300_600 : checkR2Fast28Range 5613 5626 300 600 = true := by decide +kernel
private theorem c2_5613_p1_600_900 : checkR2Fast28Range 5613 5626 600 900 = true := by decide +kernel
private theorem c2_5613_p1_900_1200 : checkR2Fast28Range 5613 5626 900 1200 = true := by decide +kernel
private theorem c2_5613_p1_1200_1500 : checkR2Fast28Range 5613 5626 1200 1500 = true := by decide +kernel
private theorem c2_5613_p1_1500_1800 : checkR2Fast28Range 5613 5626 1500 1800 = true := by decide +kernel
private theorem c2_5613_p1_1800_1871 : checkR2Fast28Range 5613 5626 1800 1871 = true := by decide +kernel
theorem cert_r2_5613_p1 : CertRange2 5613 5626 0 1871 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p1_0_300) (CertRange2.join (CertRange2.leaf c2_5613_p1_300_600) (CertRange2.leaf c2_5613_p1_600_900))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p1_900_1200) (CertRange2.leaf c2_5613_p1_1200_1500)) (CertRange2.join (CertRange2.leaf c2_5613_p1_1500_1800) (CertRange2.leaf c2_5613_p1_1800_1871))))

end Collatz.RiseCapsShort.ChainA109
