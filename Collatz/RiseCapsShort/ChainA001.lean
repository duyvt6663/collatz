import Collatz.RiseCapsKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainA001` (R3 522 rows [7] (10 rects))
-/

namespace Collatz.RiseCapsShort.ChainA001

open Collatz.RiseCapsKernel

private theorem cr_522_b7_r7_6 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 114 136 11 = true := by decide +kernel
private theorem cr_522_b7_r7_7 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 136 159 11 = true := by decide +kernel
private theorem cr_522_b7_r7_8 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 159 183 11 = true := by decide +kernel
private theorem cr_522_b7_r7_9 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 183 210 11 = true := by decide +kernel
private theorem cr_522_b7_r7_10 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 210 239 11 = true := by decide +kernel
private theorem cr_522_b7_r7_11 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 239 271 11 = true := by decide +kernel
private theorem cr_522_b7_r7_12 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 271 307 11 = true := by decide +kernel
private theorem cr_522_b7_r7_13 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 307 350 11 = true := by decide +kernel
private theorem cr_522_b7_r7_14 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 350 406 11 = true := by decide +kernel
private theorem cr_522_b7_r7_15 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b7_r7 : CertRect3 522 539 5 5 true 5 5 true 130 152 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 130) (ahi := 152) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.leaf cr_522_b7_r7_6) (CertRect3.leaf cr_522_b7_r7_7)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b7_r7_8) (CertRect3.leaf cr_522_b7_r7_9)) (CertRect3.joinS (CertRect3.leaf cr_522_b7_r7_10) (CertRect3.leaf cr_522_b7_r7_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b7_r7_12) (CertRect3.leaf cr_522_b7_r7_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b7_r7_14) (CertRect3.leaf cr_522_b7_r7_15)))))

end Collatz.RiseCapsShort.ChainA001
