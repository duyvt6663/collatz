import Collatz.RiseCapsShortR3a
import Collatz.RiseCapsShortR3b
import Collatz.RiseCapsShortR2a
import Collatz.RiseCapsShortR2b

/-!
# Hub Re-Exporting the Fast In-Kernel `shortCaps` and Medium `riseCaps30` Certificates
-/

namespace Collatz.RiseCaps

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 := Collatz.RiseCapsShortR2a.riseCap_2_11665_11686
theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 := Collatz.RiseCapsShortR2a.riseCap_2_14558_14573
theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 := Collatz.RiseCapsShortR2a.riseCap_2_17985_18007
theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 := Collatz.RiseCapsShortR2a.riseCap_2_24305_24328
theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 := Collatz.RiseCapsShortR3a.riseCap_3_122_135

end Collatz.RiseCaps

namespace Collatz.RiseCapsShort

open Collatz.RiseCaps

theorem riseCap_2_23446_23458 : RiseCap.Valid 2 23446 23458 := Collatz.RiseCapsShortR2a.riseCap_2_23446_23458
theorem riseCap_2_37763_37775 : RiseCap.Valid 2 37763 37775 := Collatz.RiseCapsShortR2a.riseCap_2_37763_37775
theorem riseCap_2_60821_60836 : RiseCap.Valid 2 60821 60836 := Collatz.RiseCapsShortR2a.riseCap_2_60821_60836
theorem riseCap_2_97951_97965 : RiseCap.Valid 2 97951 97965 := Collatz.RiseCapsShortR2a.riseCap_2_97951_97965
theorem riseCap_2_151960_151978 : RiseCap.Valid 2 151960 151978 := Collatz.RiseCapsShortR2b.riseCap_2_151960_151978
theorem riseCap_3_203_216 : RiseCap.Valid 3 203 216 := Collatz.RiseCapsShortR3a.riseCap_3_203_216
theorem riseCap_3_325_340 : RiseCap.Valid 3 325 340 := Collatz.RiseCapsShortR3a.riseCap_3_325_340
theorem riseCap_3_522_539 : RiseCap.Valid 3 522 539 := Collatz.RiseCapsShortR3b.riseCap_3_522_539

end Collatz.RiseCapsShort
