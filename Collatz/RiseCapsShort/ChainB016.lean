import Collatz.RiseCapsShort.ChainB015

/-!
# Zero-Mathlib Kernel Certificate `ChainB016` (R3 325 rows [4] (9 rects))
-/

namespace Collatz.RiseCapsShort.ChainB016

open Collatz.RiseCapsKernel

private theorem cr_325_b4_r4_3 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 46 63 10 = true := by decide +kernel
private theorem cr_325_b4_r4_4 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 63 81 10 = true := by decide +kernel
private theorem cr_325_b4_r4_5 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 81 101 10 = true := by decide +kernel
private theorem cr_325_b4_r4_6 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 101 122 10 = true := by decide +kernel
private theorem cr_325_b4_r4_7 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 122 145 10 = true := by decide +kernel
private theorem cr_325_b4_r4_8 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 145 171 10 = true := by decide +kernel
private theorem cr_325_b4_r4_9 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 171 203 10 = true := by decide +kernel
private theorem cr_325_b4_r4_10 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 203 243 10 = true := by decide +kernel
private theorem cr_325_b4_r4_11 : checkR3Rect16 325 340 5 5 true 5 5 true 59 76 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b4_r4 : CertRect3 325 340 5 5 true 5 5 true 59 76 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 59) (ahi := 76) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 59) (ahi := 76) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 59) (ahi := 76) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_3) (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_4) (CertRect3.leaf cr_325_b4_r4_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_6) (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_7) (CertRect3.leaf cr_325_b4_r4_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_9) (CertRect3.joinS (CertRect3.leaf cr_325_b4_r4_10) (CertRect3.leaf cr_325_b4_r4_11)))))

end Collatz.RiseCapsShort.ChainB016
