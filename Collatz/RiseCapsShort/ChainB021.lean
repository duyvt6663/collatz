import Collatz.RiseCapsShort.ChainB020

/-!
# Zero-Mathlib Kernel Certificate `ChainB021` (R3 522 rows [13] (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainB021

open Collatz.RiseCapsKernel

private theorem cr_522_b13_r13_12 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 271 307 11 = true := by decide +kernel
private theorem cr_522_b13_r13_13 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 307 350 11 = true := by decide +kernel
private theorem cr_522_b13_r13_14 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 350 406 11 = true := by decide +kernel
private theorem cr_522_b13_r13_15 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b13_r13 : CertRect3 522 539 5 5 true 5 5 true 293 334 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 210) (shi := 239) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 239) (shi := 271) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b13_r13_12) (CertRect3.leaf cr_522_b13_r13_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b13_r13_14) (CertRect3.leaf cr_522_b13_r13_15)))))

end Collatz.RiseCapsShort.ChainB021
