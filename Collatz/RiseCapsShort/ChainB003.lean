import Collatz.RiseCapsShort.ChainB002

/-!
# Zero-Mathlib Kernel Certificate `ChainB003` (R3 522 row 1 slice 1/2 (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainB003

open Collatz.RiseCapsKernel

private theorem cr_522_r1_s0_1 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 18 35 11 = true := by decide +kernel
private theorem cr_522_r1_s0_2 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 35 54 11 = true := by decide +kernel
private theorem cr_522_r1_s0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 54 73 11 = true := by decide +kernel
private theorem cr_522_r1_s0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 73 93 11 = true := by decide +kernel
private theorem cr_522_r1_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 93 114 11 = true := by decide +kernel
private theorem cr_522_r1_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 114 136 11 = true := by decide +kernel
private theorem cr_522_r1_s0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 136 159 11 = true := by decide +kernel
private theorem cr_522_r1_s0_8 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 159 183 11 = true := by decide +kernel
theorem cert_r3_522_r1_s0 : CertRect3 522 539 5 5 true 5 5 true 17 34 0 183 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 17) (ahi := 34) (slo := 0) (shi := 18) rfl) (CertRect3.leaf cr_522_r1_s0_1)) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s0_2) (CertRect3.leaf cr_522_r1_s0_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r1_s0_4) (CertRect3.leaf cr_522_r1_s0_5)) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s0_6) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s0_7) (CertRect3.leaf cr_522_r1_s0_8)))))

end Collatz.RiseCapsShort.ChainB003
