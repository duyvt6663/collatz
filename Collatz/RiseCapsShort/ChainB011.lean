import Collatz.RiseCapsShort.ChainB010

/-!
# Zero-Mathlib Kernel Certificate `ChainB011` (R3 522 row 6 slice 1/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainB011

open Collatz.RiseCapsKernel

private theorem cr_522_r6_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 93 114 11 = true := by decide +kernel
private theorem cr_522_r6_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 114 136 11 = true := by decide +kernel
private theorem cr_522_r6_s0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 136 159 11 = true := by decide +kernel
private theorem cr_522_r6_s0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 159 183 11 = true := by decide +kernel
private theorem cr_522_r6_s0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 183 210 11 = true := by decide +kernel
private theorem cr_522_r6_s0_10 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 210 239 11 = true := by decide +kernel
theorem cert_r3_522_r6_s0 : CertRect3 522 539 5 5 true 5 5 true 109 130 0 239 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 109) (ahi := 130) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 109) (ahi := 130) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 109) (ahi := 130) (slo := 35) (shi := 54) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 109) (ahi := 130) (slo := 54) (shi := 73) rfl) (CertRect3.vacuous (alo := 109) (ahi := 130) (slo := 73) (shi := 93) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r6_s0_5) (CertRect3.joinS (CertRect3.leaf cr_522_r6_s0_6) (CertRect3.leaf cr_522_r6_s0_7))) (CertRect3.joinS (CertRect3.leaf cr_522_r6_s0_8) (CertRect3.joinS (CertRect3.leaf cr_522_r6_s0_9) (CertRect3.leaf cr_522_r6_s0_10)))))

end Collatz.RiseCapsShort.ChainB011
