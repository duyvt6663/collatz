import Collatz.RiseCapsShort.ChainB012

/-!
# Zero-Mathlib Kernel Certificate `ChainB013` (R3 325 rows [8, 9, 10, 11] (14 rects))
-/

namespace Collatz.RiseCapsShort.ChainB013

open Collatz.RiseCapsKernel

private theorem cr_325_b7_r8_7 : checkR3Rect16 325 340 5 5 true 5 5 true 136 160 122 145 10 = true := by decide +kernel
private theorem cr_325_b7_r8_8 : checkR3Rect16 325 340 5 5 true 5 5 true 136 160 145 171 10 = true := by decide +kernel
private theorem cr_325_b7_r8_9 : checkR3Rect16 325 340 5 5 true 5 5 true 136 160 171 203 10 = true := by decide +kernel
private theorem cr_325_b7_r8_10 : checkR3Rect16 325 340 5 5 true 5 5 true 136 160 203 243 10 = true := by decide +kernel
private theorem cr_325_b7_r8_11 : checkR3Rect16 325 340 5 5 true 5 5 true 136 160 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b7_r8 : CertRect3 325 340 5 5 true 5 5 true 136 160 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 63) (shi := 81) rfl) (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 81) (shi := 101) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 136) (ahi := 160) (slo := 101) (shi := 122) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r8_7) (CertRect3.leaf cr_325_b7_r8_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r8_9) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r8_10) (CertRect3.leaf cr_325_b7_r8_11)))))

private theorem cr_325_b7_r9_8 : checkR3Rect16 325 340 5 5 true 5 5 true 160 190 145 171 10 = true := by decide +kernel
private theorem cr_325_b7_r9_9 : checkR3Rect16 325 340 5 5 true 5 5 true 160 190 171 203 10 = true := by decide +kernel
private theorem cr_325_b7_r9_10 : checkR3Rect16 325 340 5 5 true 5 5 true 160 190 203 243 10 = true := by decide +kernel
private theorem cr_325_b7_r9_11 : checkR3Rect16 325 340 5 5 true 5 5 true 160 190 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b7_r9 : CertRect3 325 340 5 5 true 5 5 true 160 190 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 63) (shi := 81) rfl) (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 81) (shi := 101) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 101) (shi := 122) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 160) (ahi := 190) (slo := 122) (shi := 145) rfl) (CertRect3.leaf cr_325_b7_r9_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r9_9) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r9_10) (CertRect3.leaf cr_325_b7_r9_11)))))

private theorem cr_325_b7_r10_9 : checkR3Rect16 325 340 5 5 true 5 5 true 190 228 171 203 10 = true := by decide +kernel
private theorem cr_325_b7_r10_10 : checkR3Rect16 325 340 5 5 true 5 5 true 190 228 203 243 10 = true := by decide +kernel
private theorem cr_325_b7_r10_11 : checkR3Rect16 325 340 5 5 true 5 5 true 190 228 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b7_r10 : CertRect3 325 340 5 5 true 5 5 true 190 228 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 63) (shi := 81) rfl) (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 81) (shi := 101) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 101) (shi := 122) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 122) (shi := 145) rfl) (CertRect3.vacuous (alo := 190) (ahi := 228) (slo := 145) (shi := 171) rfl))) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r10_9) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r10_10) (CertRect3.leaf cr_325_b7_r10_11)))))

private theorem cr_325_b7_r11_10 : checkR3Rect16 325 340 5 5 true 5 5 true 228 325 203 243 10 = true := by decide +kernel
private theorem cr_325_b7_r11_11 : checkR3Rect16 325 340 5 5 true 5 5 true 228 325 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b7_r11 : CertRect3 325 340 5 5 true 5 5 true 228 325 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 63) (shi := 81) rfl) (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 81) (shi := 101) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 101) (shi := 122) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 122) (shi := 145) rfl) (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 145) (shi := 171) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 325) (slo := 171) (shi := 203) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_b7_r11_10) (CertRect3.leaf cr_325_b7_r11_11)))))

end Collatz.RiseCapsShort.ChainB013
