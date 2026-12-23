import Collatz.RiseCapsShort.ChainC020

/-!
# Zero-Mathlib Kernel Certificate `ChainC021` (R3 522 row 10 slice 1/2 (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainC021

open Collatz.RiseCapsKernel

private theorem cr_522_r10_s0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 183 210 11 = true := by decide +kernel
private theorem cr_522_r10_s0_10 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 210 239 11 = true := by decide +kernel
private theorem cr_522_r10_s0_11 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 239 271 11 = true := by decide +kernel
private theorem cr_522_r10_s0_12 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 271 307 11 = true := by decide +kernel
theorem cert_r3_522_r10_s0 : CertRect3 522 539 5 5 true 5 5 true 201 228 0 307 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 0) (shi := 18) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 18) (shi := 35) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 35) (shi := 54) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 54) (shi := 73) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 93) (shi := 114) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 114) (shi := 136) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 136) (shi := 159) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 159) (shi := 183) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r10_s0_9) (CertRect3.leaf cr_522_r10_s0_10)) (CertRect3.joinS (CertRect3.leaf cr_522_r10_s0_11) (CertRect3.leaf cr_522_r10_s0_12)))))

end Collatz.RiseCapsShort.ChainC021
