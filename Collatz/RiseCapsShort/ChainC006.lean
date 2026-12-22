import Collatz.RiseCapsShort.ChainC005

/-!
# Zero-Mathlib Kernel Certificate `ChainC006` (R3 522 row 3 slice 1/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC006

open Collatz.RiseCapsKernel

private theorem cr_522_r3_s0_2 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 35 54 11 = true := by decide +kernel
private theorem cr_522_r3_s0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 54 73 11 = true := by decide +kernel
private theorem cr_522_r3_s0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 73 93 11 = true := by decide +kernel
private theorem cr_522_r3_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 93 114 11 = true := by decide +kernel
private theorem cr_522_r3_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 114 136 11 = true := by decide +kernel
theorem cert_r3_522_r3_s0 : CertRect3 522 539 5 5 true 5 5 true 51 70 0 136 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 51) (ahi := 70) (slo := 0) (shi := 18) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 51) (ahi := 70) (slo := 18) (shi := 35) rfl) (CertRect3.leaf cr_522_r3_s0_2))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r3_s0_3) (CertRect3.leaf cr_522_r3_s0_4)) (CertRect3.joinS (CertRect3.leaf cr_522_r3_s0_5) (CertRect3.leaf cr_522_r3_s0_6))))

end Collatz.RiseCapsShort.ChainC006
