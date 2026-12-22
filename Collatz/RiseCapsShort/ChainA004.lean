import Collatz.RiseCapsShort.ChainA003

/-!
# Zero-Mathlib Kernel Certificate `ChainA004` (R3 522 rows [9] (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainA004

open Collatz.RiseCapsKernel

private theorem cr_522_b9_r9_8 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 159 183 11 = true := by decide +kernel
private theorem cr_522_b9_r9_9 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 183 210 11 = true := by decide +kernel
private theorem cr_522_b9_r9_10 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 210 239 11 = true := by decide +kernel
private theorem cr_522_b9_r9_11 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 239 271 11 = true := by decide +kernel
private theorem cr_522_b9_r9_12 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 271 307 11 = true := by decide +kernel
private theorem cr_522_b9_r9_13 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 307 350 11 = true := by decide +kernel
private theorem cr_522_b9_r9_14 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 350 406 11 = true := by decide +kernel
private theorem cr_522_b9_r9_15 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b9_r9 : CertRect3 522 539 5 5 true 5 5 true 175 201 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b9_r9_8) (CertRect3.leaf cr_522_b9_r9_9)) (CertRect3.joinS (CertRect3.leaf cr_522_b9_r9_10) (CertRect3.leaf cr_522_b9_r9_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b9_r9_12) (CertRect3.leaf cr_522_b9_r9_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b9_r9_14) (CertRect3.leaf cr_522_b9_r9_15)))))

end Collatz.RiseCapsShort.ChainA004
