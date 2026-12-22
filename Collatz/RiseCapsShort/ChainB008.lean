import Collatz.RiseCapsShort.ChainB007

/-!
# Zero-Mathlib Kernel Certificate `ChainB008` (R3 (522,539) Tables+00)
-/

namespace Collatz.RiseCapsShort.ChainB008

open Collatz.RiseCapsKernel

private theorem ctab_522_539_0 : checkTablesR3Fast28Range 522 539 0 90 = true := by decide +kernel
private theorem ctab_522_539_1 : checkTablesR3Fast28Range 522 539 90 180 = true := by decide +kernel
private theorem ctab_522_539_2 : checkTablesR3Fast28Range 522 539 180 270 = true := by decide +kernel
private theorem ctab_522_539_3 : checkTablesR3Fast28Range 522 539 270 360 = true := by decide +kernel
private theorem ctab_522_539_4 : checkTablesR3Fast28Range 522 539 360 445 = true := by decide +kernel
private theorem ctab_522_539_5 : checkTablesR3Fast28Range 522 539 445 522 = true := by decide +kernel
theorem cert_tab_522_539 : CertTables3 522 539 0 522 := (CertTables3.join (CertTables3.join (CertTables3.leaf ctab_522_539_0) (CertTables3.join (CertTables3.leaf ctab_522_539_1) (CertTables3.leaf ctab_522_539_2))) (CertTables3.join (CertTables3.leaf ctab_522_539_3) (CertTables3.join (CertTables3.leaf ctab_522_539_4) (CertTables3.leaf ctab_522_539_5))))

private theorem cr_522_00_0_0 : checkR3Rect16 522 539 1 4 false 1 4 false 0 522 0 539 7 = true := by decide +kernel
private theorem cbr_522_00_row_0 : CertRect3 522 539 1 4 false 1 4 false 0 522 0 539 := (CertRect3.leaf cr_522_00_0_0)
theorem cert_rect_522_539_00 : CertRect3 522 539 1 4 false 1 4 false 0 522 0 539 :=
  cbr_522_00_row_0

end Collatz.RiseCapsShort.ChainB008
