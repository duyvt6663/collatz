import Collatz.RiseCapsShort.ChainA004

/-!
# Zero-Mathlib Kernel Certificate `ChainA005` (R3 522 row 2 slice 1/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainA005

open Collatz.RiseCapsKernel

private theorem cr_522_r2_s0_2 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 35 54 11 = true := by decide +kernel
private theorem cr_522_r2_s0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 54 73 11 = true := by decide +kernel
private theorem cr_522_r2_s0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 73 93 11 = true := by decide +kernel
private theorem cr_522_r2_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 93 114 11 = true := by decide +kernel
private theorem cr_522_r2_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 114 136 11 = true := by decide +kernel
theorem cert_r3_522_r2_s0 : CertRect3 522 539 5 5 true 5 5 true 34 51 0 136 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 34) (ahi := 51) (slo := 0) (shi := 18) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 34) (ahi := 51) (slo := 18) (shi := 35) rfl) (CertRect3.leaf cr_522_r2_s0_2))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r2_s0_3) (CertRect3.leaf cr_522_r2_s0_4)) (CertRect3.joinS (CertRect3.leaf cr_522_r2_s0_5) (CertRect3.leaf cr_522_r2_s0_6))))

end Collatz.RiseCapsShort.ChainA005
