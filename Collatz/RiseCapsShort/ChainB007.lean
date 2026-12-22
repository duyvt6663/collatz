import Collatz.RiseCapsShort.ChainB006

/-!
# Zero-Mathlib Kernel Certificate `ChainB007` (R3 522 row 4 slice 1/2 (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainB007

open Collatz.RiseCapsKernel

private theorem cr_522_r4_s0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 54 73 11 = true := by decide +kernel
private theorem cr_522_r4_s0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 73 93 11 = true := by decide +kernel
private theorem cr_522_r4_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 93 114 11 = true := by decide +kernel
private theorem cr_522_r4_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 114 136 11 = true := by decide +kernel
private theorem cr_522_r4_s0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 136 159 11 = true := by decide +kernel
private theorem cr_522_r4_s0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 159 183 11 = true := by decide +kernel
private theorem cr_522_r4_s0_9 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 183 210 11 = true := by decide +kernel
theorem cert_r3_522_r4_s0 : CertRect3 522 539 5 5 true 5 5 true 70 89 0 210 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 70) (ahi := 89) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 70) (ahi := 89) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 70) (ahi := 89) (slo := 35) (shi := 54) rfl) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s0_3) (CertRect3.leaf cr_522_r4_s0_4)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r4_s0_5) (CertRect3.leaf cr_522_r4_s0_6)) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s0_7) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s0_8) (CertRect3.leaf cr_522_r4_s0_9)))))

end Collatz.RiseCapsShort.ChainB007
