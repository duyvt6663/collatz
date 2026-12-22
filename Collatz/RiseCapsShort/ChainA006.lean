import Collatz.RiseCapsShort.ChainA005

/-!
# Zero-Mathlib Kernel Certificate `ChainA006` (R3 522 row 3 slice 2/2 (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainA006

open Collatz.RiseCapsKernel

private theorem cr_522_r3_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 183 210 11 = true := by decide +kernel
private theorem cr_522_r3_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 210 239 11 = true := by decide +kernel
private theorem cr_522_r3_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 239 271 11 = true := by decide +kernel
private theorem cr_522_r3_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 271 307 11 = true := by decide +kernel
private theorem cr_522_r3_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 307 350 11 = true := by decide +kernel
private theorem cr_522_r3_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 350 406 11 = true := by decide +kernel
private theorem cr_522_r3_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r3_s1 : CertRect3 522 539 5 5 true 5 5 true 51 70 183 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r3_s1_9) (CertRect3.joinS (CertRect3.leaf cr_522_r3_s1_10) (CertRect3.leaf cr_522_r3_s1_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r3_s1_12) (CertRect3.leaf cr_522_r3_s1_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r3_s1_14) (CertRect3.leaf cr_522_r3_s1_15))))

end Collatz.RiseCapsShort.ChainA006
