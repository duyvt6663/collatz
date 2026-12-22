import Collatz.RiseCapsShort.ChainA016

/-!
# Zero-Mathlib Kernel Certificate `ChainA017` (R3 203 rows [2, 3, 4] (18 rects))
-/

namespace Collatz.RiseCapsShort.ChainA017

open Collatz.RiseCapsKernel

private theorem cr_203_b1_r2_1 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 15 30 9 = true := by decide +kernel
private theorem cr_203_b1_r2_2 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 30 46 9 = true := by decide +kernel
private theorem cr_203_b1_r2_3 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 46 64 9 = true := by decide +kernel
private theorem cr_203_b1_r2_4 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 64 85 9 = true := by decide +kernel
private theorem cr_203_b1_r2_5 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 85 109 9 = true := by decide +kernel
private theorem cr_203_b1_r2_6 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 109 141 9 = true := by decide +kernel
private theorem cr_203_b1_r2_7 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b1_r2 : CertRect3 203 216 5 5 true 5 5 true 27 42 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 27) (ahi := 42) (slo := 0) (shi := 15) rfl) (CertRect3.leaf cr_203_b1_r2_1)) (CertRect3.joinS (CertRect3.leaf cr_203_b1_r2_2) (CertRect3.leaf cr_203_b1_r2_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b1_r2_4) (CertRect3.leaf cr_203_b1_r2_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b1_r2_6) (CertRect3.leaf cr_203_b1_r2_7))))

private theorem cr_203_b1_r3_2 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 30 46 9 = true := by decide +kernel
private theorem cr_203_b1_r3_3 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 46 64 9 = true := by decide +kernel
private theorem cr_203_b1_r3_4 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 64 85 9 = true := by decide +kernel
private theorem cr_203_b1_r3_5 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 85 109 9 = true := by decide +kernel
private theorem cr_203_b1_r3_6 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 109 141 9 = true := by decide +kernel
private theorem cr_203_b1_r3_7 : checkR3Rect16 203 216 5 5 true 5 5 true 42 58 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b1_r3 : CertRect3 203 216 5 5 true 5 5 true 42 58 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 42) (ahi := 58) (slo := 0) (shi := 15) rfl) (CertRect3.vacuous (alo := 42) (ahi := 58) (slo := 15) (shi := 30) rfl)) (CertRect3.joinS (CertRect3.leaf cr_203_b1_r3_2) (CertRect3.leaf cr_203_b1_r3_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b1_r3_4) (CertRect3.leaf cr_203_b1_r3_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b1_r3_6) (CertRect3.leaf cr_203_b1_r3_7))))

private theorem cr_203_b1_r4_3 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 46 64 9 = true := by decide +kernel
private theorem cr_203_b1_r4_4 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 64 85 9 = true := by decide +kernel
private theorem cr_203_b1_r4_5 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 85 109 9 = true := by decide +kernel
private theorem cr_203_b1_r4_6 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 109 141 9 = true := by decide +kernel
private theorem cr_203_b1_r4_7 : checkR3Rect16 203 216 5 5 true 5 5 true 58 77 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b1_r4 : CertRect3 203 216 5 5 true 5 5 true 58 77 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 58) (ahi := 77) (slo := 0) (shi := 15) rfl) (CertRect3.vacuous (alo := 58) (ahi := 77) (slo := 15) (shi := 30) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 58) (ahi := 77) (slo := 30) (shi := 46) rfl) (CertRect3.leaf cr_203_b1_r4_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b1_r4_4) (CertRect3.leaf cr_203_b1_r4_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b1_r4_6) (CertRect3.leaf cr_203_b1_r4_7))))

end Collatz.RiseCapsShort.ChainA017
