import Collatz.RiseCapsShort.ChainC007

/-!
# Zero-Mathlib Kernel Certificate `ChainC008` (R3 522 row 8 slice 1/2 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC008

open Collatz.RiseCapsKernel

private theorem cr_522_r8_s0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 136 159 11 = true := by decide +kernel
private theorem cr_522_r8_s0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 159 183 11 = true := by decide +kernel
private theorem cr_522_r8_s0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 183 210 11 = true := by decide +kernel
private theorem cr_522_r8_s0_10 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 210 239 11 = true := by decide +kernel
private theorem cr_522_r8_s0_11 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 239 271 11 = true := by decide +kernel
theorem cert_r3_522_r8_s0 : CertRect3 522 539 5 5 true 5 5 true 152 175 0 271 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 0) (shi := 18) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 18) (shi := 35) rfl) (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 35) (shi := 54) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 54) (shi := 73) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 93) (shi := 114) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 152) (ahi := 175) (slo := 114) (shi := 136) rfl) (CertRect3.joinS (CertRect3.leaf cr_522_r8_s0_7) (CertRect3.leaf cr_522_r8_s0_8))) (CertRect3.joinS (CertRect3.leaf cr_522_r8_s0_9) (CertRect3.joinS (CertRect3.leaf cr_522_r8_s0_10) (CertRect3.leaf cr_522_r8_s0_11)))))

end Collatz.RiseCapsShort.ChainC008
