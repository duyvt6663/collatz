import Collatz.RiseCapsShort.ChainC031

/-!
# Zero-Mathlib Kernel Certificate `ChainC032` (R3 325 rows [7] (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainC032

open Collatz.RiseCapsKernel

private theorem cr_325_b7_r7_6 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 101 122 10 = true := by decide +kernel
private theorem cr_325_b7_r7_7 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 122 145 10 = true := by decide +kernel
private theorem cr_325_b7_r7_8 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 145 171 10 = true := by decide +kernel
private theorem cr_325_b7_r7_9 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 171 203 10 = true := by decide +kernel
private theorem cr_325_b7_r7_10 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 203 243 10 = true := by decide +kernel
private theorem cr_325_b7_r7_11 : checkR3Rect16 325 340 5 5 true 5 5 true 114 136 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b7_r7 : CertRect3 325 340 5 5 true 5 5 true 114 136 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 63) (shi := 81) rfl) (CertRect3.vacuous (alo := 114) (ahi := 136) (slo := 81) (shi := 101) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b7_r7_6) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r7_7) (CertRect3.leaf cr_325_b7_r7_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r7_9) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r7_10) (CertRect3.leaf cr_325_b7_r7_11)))))

end Collatz.RiseCapsShort.ChainC032
