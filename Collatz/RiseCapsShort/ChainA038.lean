import Collatz.RiseCapsShort.ChainA037

/-!
# Zero-Mathlib Kernel Certificate `ChainA038` (R3 325 row 1 slice 2/2 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainA038

open Collatz.RiseCapsKernel

private theorem cr_325_r1_s1_7 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 122 145 10 = true := by decide +kernel
private theorem cr_325_r1_s1_8 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 145 171 10 = true := by decide +kernel
private theorem cr_325_r1_s1_9 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 171 203 10 = true := by decide +kernel
private theorem cr_325_r1_s1_10 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 203 243 10 = true := by decide +kernel
private theorem cr_325_r1_s1_11 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 243 340 10 = true := by decide +kernel
theorem cert_r3_325_r1_s1 : CertRect3 325 340 5 5 true 5 5 true 14 28 122 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_r1_s1_7) (CertRect3.leaf cr_325_r1_s1_8)) (CertRect3.joinS (CertRect3.leaf cr_325_r1_s1_9) (CertRect3.joinS (CertRect3.leaf cr_325_r1_s1_10) (CertRect3.leaf cr_325_r1_s1_11))))

end Collatz.RiseCapsShort.ChainA038
