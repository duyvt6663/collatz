import Collatz.RiseCapsShort.ChainA010

/-!
# Zero-Mathlib Kernel Certificate `ChainA011` (R3 522 rows [11] (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainA011

open Collatz.RiseCapsKernel

private theorem cr_522_b11_r11_10 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 210 239 11 = true := by decide +kernel
private theorem cr_522_b11_r11_11 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 239 271 11 = true := by decide +kernel
private theorem cr_522_b11_r11_12 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 271 307 11 = true := by decide +kernel
private theorem cr_522_b11_r11_13 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 307 350 11 = true := by decide +kernel
private theorem cr_522_b11_r11_14 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 350 406 11 = true := by decide +kernel
private theorem cr_522_b11_r11_15 : checkR3Rect16 522 539 5 5 true 5 5 true 228 259 406 539 11 = true := by decide +kernel
theorem cert_r3_522_b11_r11 : CertRect3 522 539 5 5 true 5 5 true 228 259 0 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 0) (shi := 18) rfl) (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 18) (shi := 35) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 35) (shi := 54) rfl) (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 54) (shi := 73) rfl))) (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 73) (shi := 93) rfl) (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 93) (shi := 114) rfl)) (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 114) (shi := 136) rfl) (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 136) (shi := 159) rfl)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 159) (shi := 183) rfl) (CertRect3.vacuous (alo := 228) (ahi := 259) (slo := 183) (shi := 210) rfl)) (CertRect3.joinS (CertRect3.leaf cr_522_b11_r11_10) (CertRect3.leaf cr_522_b11_r11_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_b11_r11_12) (CertRect3.leaf cr_522_b11_r11_13)) (CertRect3.joinS (CertRect3.leaf cr_522_b11_r11_14) (CertRect3.leaf cr_522_b11_r11_15)))))

end Collatz.RiseCapsShort.ChainA011
