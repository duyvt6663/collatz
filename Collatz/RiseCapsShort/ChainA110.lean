import Collatz.RiseCapsShort.ChainA109

/-!
# Zero-Mathlib Kernel Certificate `ChainA110` (R3 203 rows [5, 6, 7] (9 rects))
-/

namespace Collatz.RiseCapsShort.ChainA110

open Collatz.RiseCapsKernel

private theorem cr_203_b4_r5_4 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 64 85 9 = true := by decide +kernel
private theorem cr_203_b4_r5_5 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 85 109 9 = true := by decide +kernel
private theorem cr_203_b4_r5_6 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 109 141 9 = true := by decide +kernel
private theorem cr_203_b4_r5_7 : checkR3Rect16 203 216 5 5 true 5 5 true 77 99 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b4_r5 : CertRect3 203 216 5 5 true 5 5 true 77 99 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 77) (ahi := 99) (slo := 0) (shi := 15) rfl) (CertRect3.vacuous (alo := 77) (ahi := 99) (slo := 15) (shi := 30) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 77) (ahi := 99) (slo := 30) (shi := 46) rfl) (CertRect3.vacuous (alo := 77) (ahi := 99) (slo := 46) (shi := 64) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b4_r5_4) (CertRect3.leaf cr_203_b4_r5_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b4_r5_6) (CertRect3.leaf cr_203_b4_r5_7))))

private theorem cr_203_b4_r6_5 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 85 109 9 = true := by decide +kernel
private theorem cr_203_b4_r6_6 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 109 141 9 = true := by decide +kernel
private theorem cr_203_b4_r6_7 : checkR3Rect16 203 216 5 5 true 5 5 true 99 128 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b4_r6 : CertRect3 203 216 5 5 true 5 5 true 99 128 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 99) (ahi := 128) (slo := 0) (shi := 15) rfl) (CertRect3.vacuous (alo := 99) (ahi := 128) (slo := 15) (shi := 30) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 99) (ahi := 128) (slo := 30) (shi := 46) rfl) (CertRect3.vacuous (alo := 99) (ahi := 128) (slo := 46) (shi := 64) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 99) (ahi := 128) (slo := 64) (shi := 85) rfl) (CertRect3.leaf cr_203_b4_r6_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b4_r6_6) (CertRect3.leaf cr_203_b4_r6_7))))

private theorem cr_203_b4_r7_6 : checkR3Rect16 203 216 5 5 true 5 5 true 128 203 109 141 9 = true := by decide +kernel
private theorem cr_203_b4_r7_7 : checkR3Rect16 203 216 5 5 true 5 5 true 128 203 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b4_r7 : CertRect3 203 216 5 5 true 5 5 true 128 203 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 0) (shi := 15) rfl) (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 15) (shi := 30) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 30) (shi := 46) rfl) (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 46) (shi := 64) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 64) (shi := 85) rfl) (CertRect3.vacuous (alo := 128) (ahi := 203) (slo := 85) (shi := 109) rfl)) (CertRect3.joinS (CertRect3.leaf cr_203_b4_r7_6) (CertRect3.leaf cr_203_b4_r7_7))))

end Collatz.RiseCapsShort.ChainA110
