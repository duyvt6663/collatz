import Collatz.RiseCapsShort.ChainA088

/-!
# Zero-Mathlib Kernel Certificate `ChainA089` (R2 (23446,23458) part 1/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainA089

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
private theorem c2_23446_p1_2106_2131 : checkR2Fast28Range 23446 23458 2106 2131 = true := by decide +kernel
theorem cert_r2_23446_p1 : CertRange2 23446 23458 0 2131 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_0_162) (CertRange2.join (CertRange2.leaf c2_23446_p1_162_324) (CertRange2.leaf c2_23446_p1_324_486))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_486_648) (CertRange2.leaf c2_23446_p1_648_810)) (CertRange2.join (CertRange2.leaf c2_23446_p1_810_972) (CertRange2.leaf c2_23446_p1_972_1134)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_1134_1296) (CertRange2.join (CertRange2.leaf c2_23446_p1_1296_1458) (CertRange2.leaf c2_23446_p1_1458_1620))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p1_1620_1782) (CertRange2.leaf c2_23446_p1_1782_1944)) (CertRange2.join (CertRange2.leaf c2_23446_p1_1944_2106) (CertRange2.leaf c2_23446_p1_2106_2131)))))

end Collatz.RiseCapsShort.ChainA089
