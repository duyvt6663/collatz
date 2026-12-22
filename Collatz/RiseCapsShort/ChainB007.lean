import Collatz.RiseCapsShort.ChainB006

/-!
# Zero-Mathlib Kernel Certificate `ChainB007` (R3 522 row 7 slice 2/2 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainB007

open Collatz.RiseCapsKernel

private theorem cr_522_r7_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 239 271 11 = true := by decide +kernel
private theorem cr_522_r7_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 271 307 11 = true := by decide +kernel
private theorem cr_522_r7_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 307 350 11 = true := by decide +kernel
private theorem cr_522_r7_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 350 406 11 = true := by decide +kernel
private theorem cr_522_r7_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 130 152 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r7_s1 : CertRect3 522 539 5 5 true 5 5 true 130 152 239 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r7_s1_11) (CertRect3.leaf cr_522_r7_s1_12)) (CertRect3.joinS (CertRect3.leaf cr_522_r7_s1_13) (CertRect3.joinS (CertRect3.leaf cr_522_r7_s1_14) (CertRect3.leaf cr_522_r7_s1_15))))

end Collatz.RiseCapsShort.ChainB007
