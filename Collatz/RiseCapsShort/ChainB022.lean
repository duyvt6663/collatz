import Collatz.RiseCapsShort.ChainB021

/-!
# Zero-Mathlib Kernel Certificate `ChainB022` (R3 522 row 10 slice 2/2 (3 rects))
-/

namespace Collatz.RiseCapsShort.ChainB022

open Collatz.RiseCapsKernel

private theorem cr_522_r10_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 307 350 11 = true := by decide +kernel
private theorem cr_522_r10_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 350 406 11 = true := by decide +kernel
private theorem cr_522_r10_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 201 228 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r10_s1 : CertRect3 522 539 5 5 true 5 5 true 201 228 307 539 :=
  (CertRect3.joinS (CertRect3.leaf cr_522_r10_s1_13) (CertRect3.joinS (CertRect3.leaf cr_522_r10_s1_14) (CertRect3.leaf cr_522_r10_s1_15)))

end Collatz.RiseCapsShort.ChainB022
