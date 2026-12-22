import Collatz.RiseCapsShort.ChainB090

/-!
# Zero-Mathlib Kernel Certificate `ChainB091` (R2 (6978,6997) part 1/3 (2326 steps))
-/

namespace Collatz.RiseCapsShort.ChainB091

open Collatz.RiseCapsKernel

private theorem c2_6978_p1_0_300 : checkR2Fast28Range 6978 6997 0 300 = true := by decide +kernel
private theorem c2_6978_p1_300_600 : checkR2Fast28Range 6978 6997 300 600 = true := by decide +kernel
private theorem c2_6978_p1_600_900 : checkR2Fast28Range 6978 6997 600 900 = true := by decide +kernel
private theorem c2_6978_p1_900_1200 : checkR2Fast28Range 6978 6997 900 1200 = true := by decide +kernel
private theorem c2_6978_p1_1200_1500 : checkR2Fast28Range 6978 6997 1200 1500 = true := by decide +kernel
private theorem c2_6978_p1_1500_1800 : checkR2Fast28Range 6978 6997 1500 1800 = true := by decide +kernel
private theorem c2_6978_p1_1800_2100 : checkR2Fast28Range 6978 6997 1800 2100 = true := by decide +kernel
private theorem c2_6978_p1_2100_2326 : checkR2Fast28Range 6978 6997 2100 2326 = true := by decide +kernel
theorem cert_r2_6978_p1 : CertRange2 6978 6997 0 2326 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p1_0_300) (CertRange2.leaf c2_6978_p1_300_600)) (CertRange2.join (CertRange2.leaf c2_6978_p1_600_900) (CertRange2.leaf c2_6978_p1_900_1200))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p1_1200_1500) (CertRange2.leaf c2_6978_p1_1500_1800)) (CertRange2.join (CertRange2.leaf c2_6978_p1_1800_2100) (CertRange2.leaf c2_6978_p1_2100_2326))))

end Collatz.RiseCapsShort.ChainB091
