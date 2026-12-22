import Collatz.RiseCapsShort.ChainA080

/-!
# Zero-Mathlib Kernel Certificate `ChainA081` (R2 (23446,23458) part 1/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainA081

open Collatz.RiseCapsKernel

private theorem c2_23446_p1_0_162 : checkR2Fast28Range 23446 23458 0 162 = true := by decide +kernel
private theorem c2_23446_p1_162_324 : checkR2Fast28Range 23446 23458 162 324 = true := by decide +kernel
private theorem c2_23446_p1_324_486 : checkR2Fast28Range 23446 23458 324 486 = true := by decide +kernel
private theorem c2_23446_p1_486_648 : checkR2Fast28Range 23446 23458 486 648 = true := by decide +kernel
private theorem c2_23446_p1_648_810 : checkR2Fast28Range 23446 23458 648 810 = true := by decide +kernel
private theorem c2_23446_p1_810_972 : checkR2Fast28Range 23446 23458 810 972 = true := by decide +kernel
private theorem c2_23446_p1_972_1134 : checkR2Fast28Range 23446 23458 972 1134 = true := by decide +kernel
private theorem c2_23446_p1_1134_1296 : checkR2Fast28Range 23446 23458 1134 1296 = true := by decide +kernel
private theorem c2_23446_p1_1296_1458 : checkR2Fast28Range 23446 23458 1296 1458 = true := by decide +kernel
private theorem c2_23446_p1_1458_1620 : checkR2Fast28Range 23446 23458 1458 1620 = true := by decide +kernel
private theorem c2_23446_p1_1620_1782 : checkR2Fast28Range 23446 23458 1620 1782 = true := by decide +kernel
private theorem c2_23446_p1_1782_1944 : checkR2Fast28Range 23446 23458 1782 1944 = true := by decide +kernel
private theorem c2_23446_p1_1944_2106 : checkR2Fast28Range 23446 23458 1944 2106 = true := by decide +kernel
private theorem c2_23446_p1_2106_2268 : checkR2Fast28Range 23446 23458 2106 2268 = true := by decide +kernel
private theorem c2_23446_p1_2268_2430 : checkR2Fast28Range 23446 23458 2268 2430 = true := by decide +kernel
private theorem c2_23446_p1_2430_2592 : checkR2Fast28Range 23446 23458 2430 2592 = true := by decide +kernel
private theorem c2_23446_p1_2592_2754 : checkR2Fast28Range 23446 23458 2592 2754 = true := by decide +kernel
private theorem c2_23446_p1_2754_2916 : checkR2Fast28Range 23446 23458 2754 2916 = true := by decide +kernel
private theorem c2_23446_p1_2916_2931 : checkR2Fast28Range 23446 23458 2916 2931 = true := by decide +kernel
theorem cert_r2_23446_p1 : CertRange2 23446 23458 0 2931 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_0_162) (CertRange2.leaf c2_23446_p1_162_324)) (CertRange2.join (CertRange2.leaf c2_23446_p1_324_486) (CertRange2.leaf c2_23446_p1_486_648))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_648_810) (CertRange2.leaf c2_23446_p1_810_972)) (CertRange2.join (CertRange2.leaf c2_23446_p1_972_1134) (CertRange2.join (CertRange2.leaf c2_23446_p1_1134_1296) (CertRange2.leaf c2_23446_p1_1296_1458))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_1458_1620) (CertRange2.leaf c2_23446_p1_1620_1782)) (CertRange2.join (CertRange2.leaf c2_23446_p1_1782_1944) (CertRange2.join (CertRange2.leaf c2_23446_p1_1944_2106) (CertRange2.leaf c2_23446_p1_2106_2268)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_2268_2430) (CertRange2.leaf c2_23446_p1_2430_2592)) (CertRange2.join (CertRange2.leaf c2_23446_p1_2592_2754) (CertRange2.join (CertRange2.leaf c2_23446_p1_2754_2916) (CertRange2.leaf c2_23446_p1_2916_2931))))))

end Collatz.RiseCapsShort.ChainA081
