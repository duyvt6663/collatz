import Collatz.RiseCapsShort.ChainB017

/-!
# Zero-Mathlib Kernel Certificate `ChainB018` (R3 522 row 2 slice 3/3 (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainB018

open Collatz.RiseCapsKernel

private theorem cr_522_r2_s2_12 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 271 307 11 = true := by decide +kernel
private theorem cr_522_r2_s2_13 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 307 350 11 = true := by decide +kernel
private theorem cr_522_r2_s2_14 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 350 406 11 = true := by decide +kernel
private theorem cr_522_r2_s2_15 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r2_s2 : CertRect3 522 539 5 5 true 5 5 true 34 51 271 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r2_s2_12) (CertRect3.leaf cr_522_r2_s2_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r2_s2_14) (CertRect3.leaf cr_522_r2_s2_15)))

end Collatz.RiseCapsShort.ChainB018
