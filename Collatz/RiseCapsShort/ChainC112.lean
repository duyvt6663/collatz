import Collatz.RiseCapsShort.ChainC111

/-!
# Zero-Mathlib Kernel Certificate `ChainC112` (R2 (6978,6997) part 1/4 (1744 steps))
-/

namespace Collatz.RiseCapsShort.ChainC112

open Collatz.RiseCapsKernel

private theorem c2_6978_p1_0_300 : checkR2Fast28Range 6978 6997 0 300 = true := by decide +kernel
private theorem c2_6978_p1_300_600 : checkR2Fast28Range 6978 6997 300 600 = true := by decide +kernel
private theorem c2_6978_p1_600_900 : checkR2Fast28Range 6978 6997 600 900 = true := by decide +kernel
private theorem c2_6978_p1_900_1200 : checkR2Fast28Range 6978 6997 900 1200 = true := by decide +kernel
private theorem c2_6978_p1_1200_1500 : checkR2Fast28Range 6978 6997 1200 1500 = true := by decide +kernel
private theorem c2_6978_p1_1500_1744 : checkR2Fast28Range 6978 6997 1500 1744 = true := by decide +kernel
theorem cert_r2_6978_p1 : CertRange2 6978 6997 0 1744 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p1_0_300) (CertRange2.join (CertRange2.leaf c2_6978_p1_300_600) (CertRange2.leaf c2_6978_p1_600_900))) (CertRange2.join (CertRange2.leaf c2_6978_p1_900_1200) (CertRange2.join (CertRange2.leaf c2_6978_p1_1200_1500) (CertRange2.leaf c2_6978_p1_1500_1744))))

end Collatz.RiseCapsShort.ChainC112
