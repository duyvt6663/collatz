import Collatz.RiseCapsShort.ChainB003

/-!
# Zero-Mathlib Kernel Certificate `ChainB004` (R3 522 row 1 slice 2/2 (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainB004

open Collatz.RiseCapsKernel

private theorem cr_522_r1_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 183 210 11 = true := by decide +kernel
private theorem cr_522_r1_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 210 239 11 = true := by decide +kernel
private theorem cr_522_r1_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 239 271 11 = true := by decide +kernel
private theorem cr_522_r1_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 271 307 11 = true := by decide +kernel
private theorem cr_522_r1_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 307 350 11 = true := by decide +kernel
private theorem cr_522_r1_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 350 406 11 = true := by decide +kernel
private theorem cr_522_r1_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r1_s1 : CertRect3 522 539 5 5 true 5 5 true 17 34 183 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_9) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_10) (CertRect3.leaf cr_522_r1_s1_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_12) (CertRect3.leaf cr_522_r1_s1_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s1_14) (CertRect3.leaf cr_522_r1_s1_15))))

end Collatz.RiseCapsShort.ChainB004
