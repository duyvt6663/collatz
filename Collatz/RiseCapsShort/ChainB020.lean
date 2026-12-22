import Collatz.RiseCapsShort.ChainB019

/-!
# Zero-Mathlib Kernel Certificate `ChainB020` (R3 522 row 9 slice 1/2 (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainB020

open Collatz.RiseCapsKernel

private theorem cr_522_r9_s0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 159 183 11 = true := by decide +kernel
private theorem cr_522_r9_s0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 183 210 11 = true := by decide +kernel
private theorem cr_522_r9_s0_10 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 210 239 11 = true := by decide +kernel
private theorem cr_522_r9_s0_11 : checkR3Rect16 522 539 5 5 true 5 5 true 175 201 239 271 11 = true := by decide +kernel
theorem cert_r3_522_r9_s0 : CertRect3 522 539 5 5 true 5 5 true 175 201 0 271 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 0) (shi := 18) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 18) (shi := 35) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 35) (shi := 54) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 54) (shi := 73) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 93) (shi := 114) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 114) (shi := 136) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 175) (ahi := 201) (slo := 136) (shi := 159) rfl) (CertRect3.leaf cr_522_r9_s0_8))) (CertRect3.joinS (CertRect3.leaf cr_522_r9_s0_9) (CertRect3.joinS (CertRect3.leaf cr_522_r9_s0_10) (CertRect3.leaf cr_522_r9_s0_11)))))

end Collatz.RiseCapsShort.ChainB020
