import Collatz.RiseCapsShort.ChainB003

/-!
# Zero-Mathlib Kernel Certificate `ChainB004` (R3 522 row 1 slice 2/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainB004

open Collatz.RiseCapsKernel

private theorem cr_522_r1_s1_6 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 114 136 11 = true := by decide +kernel
private theorem cr_522_r1_s1_7 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 136 159 11 = true := by decide +kernel
private theorem cr_522_r1_s1_8 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 159 183 11 = true := by decide +kernel
private theorem cr_522_r1_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 183 210 11 = true := by decide +kernel
private theorem cr_522_r1_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 210 239 11 = true := by decide +kernel
theorem cert_r3_522_r1_s1 : CertRect3 522 539 5 5 true 5 5 true 17 34 114 239 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_6) (CertRect3.leaf cr_522_r1_s1_7)) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_8) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_9) (CertRect3.leaf cr_522_r1_s1_10))))

end Collatz.RiseCapsShort.ChainB004
