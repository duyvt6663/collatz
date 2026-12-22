import Collatz.RiseCapsShort.ChainA006

/-!
# Zero-Mathlib Kernel Certificate `ChainA007` (R3 522 rows [10] (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainA007

open Collatz.RiseCapsKernel

private theorem cr_522_b10_r10_9 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 183 210 11 = true := by decide +kernel
private theorem cr_522_b10_r10_10 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 210 239 11 = true := by decide +kernel
private theorem cr_522_b10_r10_11 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 239 271 11 = true := by decide +kernel
private theorem cr_522_b10_r10_12 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 271 307 11 = true := by decide +kernel
private theorem cr_522_b10_r10_13 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 307 350 11 = true := by decide +kernel
private theorem cr_522_b10_r10_14 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 350 406 11 = true := by decide +kernel
private theorem cr_522_b10_r10_15 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b10_r10 : CertRect3 522 539 5 5 true 5 5 true 201 228 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 201) (ahi := 228) (slo := 159) (shi := 183) rfl) (CertRect3.leaf cr_522_b10_r10_9)) (CertRect3.joinS (CertRect3.leaf cr_522_b10_r10_10) (CertRect3.leaf cr_522_b10_r10_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b10_r10_12) (CertRect3.leaf cr_522_b10_r10_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b10_r10_14) (CertRect3.leaf cr_522_b10_r10_15)))))

end Collatz.RiseCapsShort.ChainA007
