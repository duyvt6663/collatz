import Collatz.RiseCapsShort.ChainA008

/-!
# Zero-Mathlib Kernel Certificate `ChainA009` (R3 522 row 4 slice 2/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainA009

open Collatz.RiseCapsKernel

private theorem cr_522_r4_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 210 239 11 = true := by decide +kernel
private theorem cr_522_r4_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 239 271 11 = true := by decide +kernel
private theorem cr_522_r4_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 271 307 11 = true := by decide +kernel
private theorem cr_522_r4_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 307 350 11 = true := by decide +kernel
private theorem cr_522_r4_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 350 406 11 = true := by decide +kernel
private theorem cr_522_r4_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 70 89 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r4_s1 : CertRect3 522 539 5 5 true 5 5 true 70 89 210 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r4_s1_10) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s1_11) (CertRect3.leaf cr_522_r4_s1_12))) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s1_13) (CertRect3.joinS (CertRect3.leaf cr_522_r4_s1_14) (CertRect3.leaf cr_522_r4_s1_15))))

end Collatz.RiseCapsShort.ChainA009
