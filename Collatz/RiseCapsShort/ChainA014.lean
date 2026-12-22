import Collatz.RiseCapsShort.ChainA013

/-!
# Zero-Mathlib Kernel Certificate `ChainA014` (R3 (325,340) Base)
-/

namespace Collatz.RiseCapsShort.ChainA014

open Collatz.RiseCapsKernel

private theorem ctab_325_340_0 : checkTablesR3Fast28Range 325 340 0 165 = true := by decide +kernel
private theorem ctab_325_340_1 : checkTablesR3Fast28Range 325 340 165 325 = true := by decide +kernel
theorem cert_tab_325_340 : CertTables3 325 340 0 325 := (CertTables3.join (CertTables3.leaf ctab_325_340_0) (CertTables3.leaf ctab_325_340_1))

private theorem cr_325_00_0_0 : checkR3Rect16 325 340 1 4 false 1 4 false 0 325 0 340 6 = true := by decide +kernel
private theorem cbr_325_00_row_0 : CertRect3 325 340 1 4 false 1 4 false 0 325 0 340 := (CertRect3.leaf cr_325_00_0_0)
theorem cert_rect_325_340_00 : CertRect3 325 340 1 4 false 1 4 false 0 325 0 340 :=
  cbr_325_00_row_0

private theorem cr_325_01_0_0 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 0 46 7 = true := by decide +kernel
private theorem cr_325_01_0_1 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 46 101 7 = true := by decide +kernel
private theorem cr_325_01_0_2 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 101 171 7 = true := by decide +kernel
private theorem cr_325_01_0_3 : checkR3Rect16 325 340 1 4 false 5 5 true 0 325 171 340 7 = true := by decide +kernel
private theorem cbr_325_01_row_0 : CertRect3 325 340 1 4 false 5 5 true 0 325 0 340 := (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_01_0_0) (CertRect3.leaf cr_325_01_0_1)) (CertRect3.joinS (CertRect3.leaf cr_325_01_0_2) (CertRect3.leaf cr_325_01_0_3)))
theorem cert_rect_325_340_01 : CertRect3 325 340 1 4 false 5 5 true 0 325 0 340 :=
  cbr_325_01_row_0

private theorem cr_325_10_0_0 : checkR3Rect16 325 340 5 5 true 1 4 false 0 43 0 340 7 = true := by decide +kernel
private theorem cbr_325_10_row_0 : CertRect3 325 340 5 5 true 1 4 false 0 43 0 340 := (CertRect3.leaf cr_325_10_0_0)
private theorem cr_325_10_1_0 : checkR3Rect16 325 340 5 5 true 1 4 false 43 94 0 340 7 = true := by decide +kernel
private theorem cbr_325_10_row_1 : CertRect3 325 340 5 5 true 1 4 false 43 94 0 340 := (CertRect3.leaf cr_325_10_1_0)
private theorem cr_325_10_2_0 : checkR3Rect16 325 340 5 5 true 1 4 false 94 160 0 340 7 = true := by decide +kernel
private theorem cbr_325_10_row_2 : CertRect3 325 340 5 5 true 1 4 false 94 160 0 340 := (CertRect3.leaf cr_325_10_2_0)
private theorem cr_325_10_3_0 : checkR3Rect16 325 340 5 5 true 1 4 false 160 325 0 340 7 = true := by decide +kernel
private theorem cbr_325_10_row_3 : CertRect3 325 340 5 5 true 1 4 false 160 325 0 340 := (CertRect3.leaf cr_325_10_3_0)
theorem cert_rect_325_340_10 : CertRect3 325 340 5 5 true 1 4 false 0 325 0 340 :=
  (CertRect3.joinA (CertRect3.joinA cbr_325_10_row_0 cbr_325_10_row_1) (CertRect3.joinA cbr_325_10_row_2 cbr_325_10_row_3))

end Collatz.RiseCapsShort.ChainA014
