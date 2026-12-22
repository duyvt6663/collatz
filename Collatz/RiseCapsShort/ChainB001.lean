import Collatz.RiseCapsKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainB001` (R3 522 rows [8] (9 rects))
-/

namespace Collatz.RiseCapsShort.ChainB001

open Collatz.RiseCapsKernel

private theorem cr_522_b8_r8_7 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 136 159 11 = true := by decide +kernel
private theorem cr_522_b8_r8_8 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 159 183 11 = true := by decide +kernel
private theorem cr_522_b8_r8_9 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 183 210 11 = true := by decide +kernel
private theorem cr_522_b8_r8_10 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 210 239 11 = true := by decide +kernel
private theorem cr_522_b8_r8_11 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 239 271 11 = true := by decide +kernel
private theorem cr_522_b8_r8_12 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 271 307 11 = true := by decide +kernel
private theorem cr_522_b8_r8_13 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 307 350 11 = true := by decide +kernel
private theorem cr_522_b8_r8_14 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 350 406 11 = true := by decide +kernel
private theorem cr_522_b8_r8_15 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b8_r8 : CertRect3 522 539 5 5 true 5 5 true 152 175 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 114) (shi := 136) rfl) (CertRect3.leaf cr_522_b8_r8_7)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b8_r8_8) (CertRect3.leaf cr_522_b8_r8_9)) (CertRect3.joinS (CertRect3.leaf cr_522_b8_r8_10) (CertRect3.leaf cr_522_b8_r8_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b8_r8_12) (CertRect3.leaf cr_522_b8_r8_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b8_r8_14) (CertRect3.leaf cr_522_b8_r8_15)))))

end Collatz.RiseCapsShort.ChainB001
