import Collatz.RiseCapsShort.ChainB001

/-!
# Zero-Mathlib Kernel Certificate `ChainB002` (R3 522 rows [12, 13] (9 rects))
-/

namespace Collatz.RiseCapsShort.ChainB002

open Collatz.RiseCapsKernel

private theorem cr_522_b12_r12_11 : checkR3Rect16 522 539 5 5 true 5 5 true 259 293 239 271 11 = true := by decide +kernel
private theorem cr_522_b12_r12_12 : checkR3Rect16 522 539 5 5 true 5 5 true 259 293 271 307 11 = true := by decide +kernel
private theorem cr_522_b12_r12_13 : checkR3Rect16 522 539 5 5 true 5 5 true 259 293 307 350 11 = true := by decide +kernel
private theorem cr_522_b12_r12_14 : checkR3Rect16 522 539 5 5 true 5 5 true 259 293 350 406 11 = true := by decide +kernel
private theorem cr_522_b12_r12_15 : checkR3Rect16 522 539 5 5 true 5 5 true 259 293 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b12_r12 : CertRect3 522 539 5 5 true 5 5 true 259 293 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 259) (ahi := 293) (slo := 210) (shi := 239) rfl) (CertRect3.leaf cr_522_b12_r12_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b12_r12_12) (CertRect3.leaf cr_522_b12_r12_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b12_r12_14) (CertRect3.leaf cr_522_b12_r12_15)))))

private theorem cr_522_b12_r13_12 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 271 307 11 = true := by decide +kernel
private theorem cr_522_b12_r13_13 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 307 350 11 = true := by decide +kernel
private theorem cr_522_b12_r13_14 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 350 406 11 = true := by decide +kernel
private theorem cr_522_b12_r13_15 : checkR3Rect16 522 539 5 5 true 5 5 true 293 334 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b12_r13 : CertRect3 522 539 5 5 true 5 5 true 293 334 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 210) (shi := 239) rfl) (CertRect3.vacuous (alo := 293) (ahi := 334) (slo := 239) (shi := 271) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b12_r13_12) (CertRect3.leaf cr_522_b12_r13_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b12_r13_14) (CertRect3.leaf cr_522_b12_r13_15)))))

end Collatz.RiseCapsShort.ChainB002
