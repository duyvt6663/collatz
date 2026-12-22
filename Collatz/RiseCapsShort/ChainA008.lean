import Collatz.RiseCapsShort.ChainA007

/-!
# Zero-Mathlib Kernel Certificate `ChainA008` (R3 (522,539) Bucket 01)
-/

namespace Collatz.RiseCapsShort.ChainA008

open Collatz.RiseCapsKernel

private theorem cr_522_01_0_0 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 0 35 7 = true := by decide +kernel
private theorem cr_522_01_0_1 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 35 73 7 = true := by decide +kernel
private theorem cr_522_01_0_2 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 73 114 7 = true := by decide +kernel
private theorem cr_522_01_0_3 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 114 159 7 = true := by decide +kernel
private theorem cr_522_01_0_4 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 159 210 7 = true := by decide +kernel
private theorem cr_522_01_0_5 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 210 271 7 = true := by decide +kernel
private theorem cr_522_01_0_6 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 271 350 7 = true := by decide +kernel
private theorem cr_522_01_0_7 : checkR3Rect16 522 539 1 4 false 5 5 true 0 522 350 539 7 = true := by decide +kernel
private theorem cbr_522_01_row_0 : CertRect3 522 539 1 4 false 5 5 true 0 522 0 539 := (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_01_0_0) (CertRect3.leaf cr_522_01_0_1)) (CertRect3.joinS (CertRect3.leaf cr_522_01_0_2) (CertRect3.leaf cr_522_01_0_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_01_0_4) (CertRect3.leaf cr_522_01_0_5)) (CertRect3.joinS (CertRect3.leaf cr_522_01_0_6) (CertRect3.leaf cr_522_01_0_7))))
theorem cert_rect_522_539_01 : CertRect3 522 539 1 4 false 5 5 true 0 522 0 539 :=
  cbr_522_01_row_0

end Collatz.RiseCapsShort.ChainA008
