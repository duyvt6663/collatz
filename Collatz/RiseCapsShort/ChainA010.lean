import Collatz.RiseCapsShort.ChainA009

/-!
# Zero-Mathlib Kernel Certificate `ChainA010` (R3 522 row 5 slice 2/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainA010

open Collatz.RiseCapsKernel

private theorem cr_522_r5_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 210 239 11 = true := by decide +kernel
private theorem cr_522_r5_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 239 271 11 = true := by decide +kernel
private theorem cr_522_r5_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 271 307 11 = true := by decide +kernel
private theorem cr_522_r5_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 307 350 11 = true := by decide +kernel
private theorem cr_522_r5_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 350 406 11 = true := by decide +kernel
private theorem cr_522_r5_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 89 109 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r5_s1 : CertRect3 522 539 5 5 true 5 5 true 89 109 210 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r5_s1_10) (CertRect3.joinS (CertRect3.leaf cr_522_r5_s1_11) (CertRect3.leaf cr_522_r5_s1_12))) (CertRect3.joinS (CertRect3.leaf cr_522_r5_s1_13) (CertRect3.joinS (CertRect3.leaf cr_522_r5_s1_14) (CertRect3.leaf cr_522_r5_s1_15))))

end Collatz.RiseCapsShort.ChainA010
