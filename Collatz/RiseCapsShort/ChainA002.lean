import Collatz.RiseCapsShort.ChainA001

/-!
# Zero-Mathlib Kernel Certificate `ChainA002` (R3 522 row 0 slice 1/2 (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainA002

open Collatz.RiseCapsKernel

private theorem cr_522_r0_s0_0 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 0 18 11 = true := by decide +kernel
private theorem cr_522_r0_s0_1 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 18 35 11 = true := by decide +kernel
private theorem cr_522_r0_s0_2 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 35 54 11 = true := by decide +kernel
private theorem cr_522_r0_s0_3 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 54 73 11 = true := by decide +kernel
private theorem cr_522_r0_s0_4 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 73 93 11 = true := by decide +kernel
private theorem cr_522_r0_s0_5 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 93 114 11 = true := by decide +kernel
private theorem cr_522_r0_s0_6 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 114 136 11 = true := by decide +kernel
private theorem cr_522_r0_s0_7 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 136 159 11 = true := by decide +kernel
theorem cert_r3_522_r0_s0 : CertRect3 522 539 5 5 true 5 5 true 0 17 0 159 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s0_0) (CertRect3.leaf cr_522_r0_s0_1)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s0_2) (CertRect3.leaf cr_522_r0_s0_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s0_4) (CertRect3.leaf cr_522_r0_s0_5)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s0_6) (CertRect3.leaf cr_522_r0_s0_7))))

end Collatz.RiseCapsShort.ChainA002
