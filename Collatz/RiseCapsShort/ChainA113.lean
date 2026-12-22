import Collatz.RiseCapsShort.ChainA112

/-!
# Zero-Mathlib Kernel Certificate `ChainA113` (R3 203 rows [0] (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainA113

open Collatz.RiseCapsKernel

private theorem cr_203_b0_r0_0 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 0 15 9 = true := by decide +kernel
private theorem cr_203_b0_r0_1 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 15 30 9 = true := by decide +kernel
private theorem cr_203_b0_r0_2 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 30 46 9 = true := by decide +kernel
private theorem cr_203_b0_r0_3 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 46 64 9 = true := by decide +kernel
private theorem cr_203_b0_r0_4 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 64 85 9 = true := by decide +kernel
private theorem cr_203_b0_r0_5 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 85 109 9 = true := by decide +kernel
private theorem cr_203_b0_r0_6 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 109 141 9 = true := by decide +kernel
private theorem cr_203_b0_r0_7 : checkR3Rect16 203 216 5 5 true 5 5 true 0 13 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b0_r0 : CertRect3 203 216 5 5 true 5 5 true 0 13 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b0_r0_0) (CertRect3.leaf cr_203_b0_r0_1)) (CertRect3.joinS (CertRect3.leaf cr_203_b0_r0_2) (CertRect3.leaf cr_203_b0_r0_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b0_r0_4) (CertRect3.leaf cr_203_b0_r0_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b0_r0_6) (CertRect3.leaf cr_203_b0_r0_7))))

end Collatz.RiseCapsShort.ChainA113
