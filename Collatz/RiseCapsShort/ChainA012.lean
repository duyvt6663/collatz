import Collatz.RiseCapsShort.ChainA011

/-!
# Zero-Mathlib Kernel Certificate `ChainA012` (R3 522 rows [14, 15] (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainA012

open Collatz.RiseCapsKernel

private theorem cr_522_b13_r14_13 : checkR3Rect16 522 539 5 5 true 5 5 true 334 388 307 350 11 = true := by decide +kernel
private theorem cr_522_b13_r14_14 : checkR3Rect16 522 539 5 5 true 5 5 true 334 388 350 406 11 = true := by decide +kernel
private theorem cr_522_b13_r14_15 : checkR3Rect16 522 539 5 5 true 5 5 true 334 388 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b13_r14 : CertRect3 522 539 5 5 true 5 5 true 334 388 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 210) (shi := 239) rfl) (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 239) (shi := 271) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 334) (ahi := 388) (slo := 271) (shi := 307) rfl) (CertRect3.leaf cr_522_b13_r14_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b13_r14_14) (CertRect3.leaf cr_522_b13_r14_15)))))

private theorem cr_522_b13_r15_14 : checkR3Rect16 522 539 5 5 true 5 5 true 388 522 350 406 11 = true := by decide +kernel
private theorem cr_522_b13_r15_15 : checkR3Rect16 522 539 5 5 true 5 5 true 388 522 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b13_r15 : CertRect3 522 539 5 5 true 5 5 true 388 522 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 210) (shi := 239) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 239) (shi := 271) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 271) (shi := 307) rfl) (CertRect3.vacuous (alo := 388) (ahi := 522) (slo := 307) (shi := 350) rfl)) (CertRect3.joinS (CertRect3.leaf cr_522_b13_r15_14) (CertRect3.leaf cr_522_b13_r15_15)))))

end Collatz.RiseCapsShort.ChainA012
