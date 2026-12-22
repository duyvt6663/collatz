import Collatz.RiseCapsShort.ChainB004

/-!
# Zero-Mathlib Kernel Certificate `ChainB005` (R3 522 row 2 slice 2/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainB005

open Collatz.RiseCapsKernel

private theorem cr_522_r2_s1_7 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 136 159 11 = true := by decide +kernel
private theorem cr_522_r2_s1_8 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 159 183 11 = true := by decide +kernel
private theorem cr_522_r2_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 183 210 11 = true := by decide +kernel
private theorem cr_522_r2_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 210 239 11 = true := by decide +kernel
private theorem cr_522_r2_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 34 51 239 271 11 = true := by decide +kernel
theorem cert_r3_522_r2_s1 : CertRect3 522 539 5 5 true 5 5 true 34 51 136 271 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r2_s1_7) (CertRect3.leaf cr_522_r2_s1_8)) (CertRect3.joinS (CertRect3.leaf cr_522_r2_s1_9) (CertRect3.joinS (CertRect3.leaf cr_522_r2_s1_10) (CertRect3.leaf cr_522_r2_s1_11))))

end Collatz.RiseCapsShort.ChainB005
