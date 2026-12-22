import Collatz.RiseCapsShort.ChainB017

/-!
# Zero-Mathlib Kernel Certificate `ChainB018` (R3 (203,216) Base)
-/

namespace Collatz.RiseCapsShort.ChainB018

open Collatz.RiseCapsKernel

private theorem ctab_203_216_0 : checkTablesR3Fast28Range 203 216 0 203 = true := by decide +kernel
theorem cert_tab_203_216 : CertTables3 203 216 0 203 := (CertTables3.leaf ctab_203_216_0)

private theorem cr_203_00_0_0 : checkR3Rect16 203 216 1 4 false 1 4 false 0 203 0 216 6 = true := by decide +kernel
private theorem cbr_203_00_row_0 : CertRect3 203 216 1 4 false 1 4 false 0 203 0 216 := (CertRect3.leaf cr_203_00_0_0)
theorem cert_rect_203_216_00 : CertRect3 203 216 1 4 false 1 4 false 0 203 0 216 :=
  cbr_203_00_row_0

private theorem cr_203_01_0_0 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 0 40 7 = true := by decide +kernel
private theorem cr_203_01_0_1 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 40 92 7 = true := by decide +kernel
private theorem cr_203_01_0_2 : checkR3Rect16 203 216 1 4 false 5 5 true 0 203 92 216 7 = true := by decide +kernel
private theorem cbr_203_01_row_0 : CertRect3 203 216 1 4 false 5 5 true 0 203 0 216 := (CertRect3.joinS (CertRect3.leaf cr_203_01_0_0) (CertRect3.joinS (CertRect3.leaf cr_203_01_0_1) (CertRect3.leaf cr_203_01_0_2)))
theorem cert_rect_203_216_01 : CertRect3 203 216 1 4 false 5 5 true 0 203 0 216 :=
  cbr_203_01_row_0

private theorem cr_203_10_0_0 : checkR3Rect16 203 216 5 5 true 1 4 false 0 37 0 216 7 = true := by decide +kernel
private theorem cbr_203_10_row_0 : CertRect3 203 216 5 5 true 1 4 false 0 37 0 216 := (CertRect3.leaf cr_203_10_0_0)
private theorem cr_203_10_1_0 : checkR3Rect16 203 216 5 5 true 1 4 false 37 84 0 216 7 = true := by decide +kernel
private theorem cbr_203_10_row_1 : CertRect3 203 216 5 5 true 1 4 false 37 84 0 216 := (CertRect3.leaf cr_203_10_1_0)
private theorem cr_203_10_2_0 : checkR3Rect16 203 216 5 5 true 1 4 false 84 203 0 216 7 = true := by decide +kernel
private theorem cbr_203_10_row_2 : CertRect3 203 216 5 5 true 1 4 false 84 203 0 216 := (CertRect3.leaf cr_203_10_2_0)
theorem cert_rect_203_216_10 : CertRect3 203 216 5 5 true 1 4 false 0 203 0 216 :=
  (CertRect3.joinA cbr_203_10_row_0 (CertRect3.joinA cbr_203_10_row_1 cbr_203_10_row_2))

end Collatz.RiseCapsShort.ChainB018
