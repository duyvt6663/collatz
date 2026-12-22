import Collatz.RiseCapsShort.ChainB008

/-!
# Zero-Mathlib Kernel Certificate `ChainB009` (R3 (522,539) Bucket 10)
-/

namespace Collatz.RiseCapsShort.ChainB009

open Collatz.RiseCapsKernel

private theorem cr_522_10_0_0 : checkR3Rect16 522 539 5 5 true 1 4 false 0 34 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_0 : CertRect3 522 539 5 5 true 1 4 false 0 34 0 539 := (CertRect3.leaf cr_522_10_0_0)
private theorem cr_522_10_1_0 : checkR3Rect16 522 539 5 5 true 1 4 false 34 70 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_1 : CertRect3 522 539 5 5 true 1 4 false 34 70 0 539 := (CertRect3.leaf cr_522_10_1_0)
private theorem cr_522_10_2_0 : checkR3Rect16 522 539 5 5 true 1 4 false 70 109 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_2 : CertRect3 522 539 5 5 true 1 4 false 70 109 0 539 := (CertRect3.leaf cr_522_10_2_0)
private theorem cr_522_10_3_0 : checkR3Rect16 522 539 5 5 true 1 4 false 109 152 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_3 : CertRect3 522 539 5 5 true 1 4 false 109 152 0 539 := (CertRect3.leaf cr_522_10_3_0)
private theorem cr_522_10_4_0 : checkR3Rect16 522 539 5 5 true 1 4 false 152 201 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_4 : CertRect3 522 539 5 5 true 1 4 false 152 201 0 539 := (CertRect3.leaf cr_522_10_4_0)
private theorem cr_522_10_5_0 : checkR3Rect16 522 539 5 5 true 1 4 false 201 259 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_5 : CertRect3 522 539 5 5 true 1 4 false 201 259 0 539 := (CertRect3.leaf cr_522_10_5_0)
private theorem cr_522_10_6_0 : checkR3Rect16 522 539 5 5 true 1 4 false 259 334 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_6 : CertRect3 522 539 5 5 true 1 4 false 259 334 0 539 := (CertRect3.leaf cr_522_10_6_0)
private theorem cr_522_10_7_0 : checkR3Rect16 522 539 5 5 true 1 4 false 334 522 0 539 7 = true := by decide +kernel
private theorem cbr_522_10_row_7 : CertRect3 522 539 5 5 true 1 4 false 334 522 0 539 := (CertRect3.leaf cr_522_10_7_0)
theorem cert_rect_522_539_10 : CertRect3 522 539 5 5 true 1 4 false 0 522 0 539 :=
  (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA cbr_522_10_row_0 cbr_522_10_row_1) (CertRect3.joinA cbr_522_10_row_2 cbr_522_10_row_3)) (CertRect3.joinA (CertRect3.joinA cbr_522_10_row_4 cbr_522_10_row_5) (CertRect3.joinA cbr_522_10_row_6 cbr_522_10_row_7)))

end Collatz.RiseCapsShort.ChainB009
