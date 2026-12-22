import Collatz.RiseCapsShort.R2_11665
import Collatz.RiseCapsShort.R2_14558
import Collatz.RiseCapsShort.R2_17985
import Collatz.RiseCapsShort.R2_23446
import Collatz.RiseCapsShort.R2_24305
import Collatz.RiseCapsShort.R2_37763_Part1
import Collatz.RiseCapsShort.R2_37763_Part2
import Collatz.RiseCapsShort.R2_60821_Part1
import Collatz.RiseCapsShort.R2_60821_Part2
import Collatz.RiseCapsShort.R2_60821_Part3
import Collatz.RiseCapsShort.R2_97951_Part1
import Collatz.RiseCapsShort.R2_97951_Part2
import Collatz.RiseCapsShort.R2_97951_Part3
import Collatz.RiseCapsShort.R2_97951_Part4
import Collatz.RiseCapsShort.R2_97951_Part5
import Collatz.RiseCapsShort.R2_97951_Part6
import Collatz.RiseCapsShort.R2_151960_Part1
import Collatz.RiseCapsShort.R2_151960_Part2
import Collatz.RiseCapsShort.R2_151960_Part3
import Collatz.RiseCapsShort.R2_151960_Part4
import Collatz.RiseCapsShort.R2_151960_Part5
import Collatz.RiseCapsShort.R2_151960_Part6
import Collatz.RiseCapsShort.R2_151960_Part7
import Collatz.RiseCapsShort.R2_151960_Part8
import Collatz.RiseCapsShort.R2_151960_Part9
import Collatz.RiseCapsShort.R2_151960_Part10
import Collatz.RiseCapsShort.R3_122
import Collatz.RiseCapsShort.R3_203_Base
import Collatz.RiseCapsShort.R3_203_Part1
import Collatz.RiseCapsShort.R3_325_Base
import Collatz.RiseCapsShort.R3_325_Part1
import Collatz.RiseCapsShort.R3_325_Part2
import Collatz.RiseCapsShort.R3_325_Part3
import Collatz.RiseCapsShort.R3_522_Base
import Collatz.RiseCapsShort.R3_522_Part1
import Collatz.RiseCapsShort.R3_522_Part2
import Collatz.RiseCapsShort.R3_522_Part3
import Collatz.RiseCapsShort.R3_522_Part4
import Collatz.RiseCapsShort.R3_522_Part5
import Collatz.RiseCapsShort.R3_522_Part6
import Collatz.RiseCapsShort.R3_522_Part7
import Collatz.RiseCapsShort.R3_522_Part8

/-!
# Hub Re-Exporting Modular Low-Memory In-Kernel `shortCaps` and Medium `riseCaps30` Certificates
-/

namespace Collatz.RiseCaps

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 := Collatz.RiseCapsShort.R2_11665.riseCap_2_11665_11686
theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 := Collatz.RiseCapsShort.R2_14558.riseCap_2_14558_14573
theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 := Collatz.RiseCapsShort.R2_17985.riseCap_2_17985_18007
theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 := Collatz.RiseCapsShort.R2_24305.riseCap_2_24305_24328
theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 := Collatz.RiseCapsShort.R3_122.riseCap_3_122_135

end Collatz.RiseCaps

namespace Collatz.RiseCapsShort

open Collatz.RiseCaps Collatz.RiseCapsFastR3

theorem riseCap_2_23446_23458 : RiseCap.Valid 2 23446 23458 := Collatz.RiseCapsShort.R2_23446.riseCap_2_23446_23458

theorem riseCap_2_37763_37775 : RiseCap.Valid 2 37763 37775 :=
  validRange2_to_valid (validRange2_join Collatz.RiseCapsShort.R2_37763_Part1.range_2_37763_37775_0_18882 Collatz.RiseCapsShort.R2_37763_Part2.range_2_37763_37775_18882_37763)

theorem riseCap_2_60821_60836 : RiseCap.Valid 2 60821 60836 :=
  validRange2_to_valid (validRange2_join Collatz.RiseCapsShort.R2_60821_Part1.range_2_60821_60836_0_20274 (validRange2_join Collatz.RiseCapsShort.R2_60821_Part2.range_2_60821_60836_20274_40547 Collatz.RiseCapsShort.R2_60821_Part3.range_2_60821_60836_40547_60821))

theorem riseCap_2_97951_97965 : RiseCap.Valid 2 97951 97965 :=
  validRange2_to_valid (validRange2_join (validRange2_join Collatz.RiseCapsShort.R2_97951_Part1.range_2_97951_97965_0_16325 (validRange2_join Collatz.RiseCapsShort.R2_97951_Part2.range_2_97951_97965_16325_32650 Collatz.RiseCapsShort.R2_97951_Part3.range_2_97951_97965_32650_48976)) (validRange2_join Collatz.RiseCapsShort.R2_97951_Part4.range_2_97951_97965_48976_65301 (validRange2_join Collatz.RiseCapsShort.R2_97951_Part5.range_2_97951_97965_65301_81626 Collatz.RiseCapsShort.R2_97951_Part6.range_2_97951_97965_81626_97951)))

theorem riseCap_2_151960_151978 : RiseCap.Valid 2 151960 151978 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join Collatz.RiseCapsShort.R2_151960_Part1.range_2_151960_151978_0_15196 Collatz.RiseCapsShort.R2_151960_Part2.range_2_151960_151978_15196_30392) (validRange2_join Collatz.RiseCapsShort.R2_151960_Part3.range_2_151960_151978_30392_45588 (validRange2_join Collatz.RiseCapsShort.R2_151960_Part4.range_2_151960_151978_45588_60784 Collatz.RiseCapsShort.R2_151960_Part5.range_2_151960_151978_60784_75980))) (validRange2_join (validRange2_join Collatz.RiseCapsShort.R2_151960_Part6.range_2_151960_151978_75980_91176 Collatz.RiseCapsShort.R2_151960_Part7.range_2_151960_151978_91176_106372) (validRange2_join Collatz.RiseCapsShort.R2_151960_Part8.range_2_151960_151978_106372_121568 (validRange2_join Collatz.RiseCapsShort.R2_151960_Part9.range_2_151960_151978_121568_136764 Collatz.RiseCapsShort.R2_151960_Part10.range_2_151960_151978_136764_151960))))

private theorem vb3_203_216_11 : ValidBucketSlice3 203 216 5 5 true 5 5 true 0 16777218 :=
  validBucketRect3_to_slice (by decide) R3_203_Base.tab_203_216 Collatz.RiseCapsShort.R3_203_Part1.rect_203_part1

theorem riseCap_3_203_216 : RiseCap.Valid 3 203 216 :=
  validBuckets3_to_valid (H := 5) (by decide)
    R3_203_Base.vb3_203_216_00 R3_203_Base.vb3_203_216_01 R3_203_Base.vb3_203_216_10 vb3_203_216_11

private theorem vb3_325_340_11 : ValidBucketSlice3 325 340 5 5 true 5 5 true 0 67108866 :=
  validBucketRect3_to_slice (by decide) R3_325_Base.tab_325_340 (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_325_Part1.rect_325_part1 (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_325_Part2.rect_325_part2 Collatz.RiseCapsShort.R3_325_Part3.rect_325_part3))

theorem riseCap_3_325_340 : RiseCap.Valid 3 325 340 :=
  validBuckets3_to_valid (H := 5) (by decide)
    R3_325_Base.vb3_325_340_00 R3_325_Base.vb3_325_340_01 R3_325_Base.vb3_325_340_10 vb3_325_340_11

private theorem vb3_522_539_11 : ValidBucketSlice3 522 539 5 5 true 5 5 true 0 268435458 :=
  validBucketRect3_to_slice (by decide) R3_522_Base.tab_522_539 (Collatz.RiseCapsFastR3.validBucketRect3_joinA (Collatz.RiseCapsFastR3.validBucketRect3_joinA (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_522_Part1.rect_522_part1 Collatz.RiseCapsShort.R3_522_Part2.rect_522_part2) (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_522_Part3.rect_522_part3 Collatz.RiseCapsShort.R3_522_Part4.rect_522_part4)) (Collatz.RiseCapsFastR3.validBucketRect3_joinA (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_522_Part5.rect_522_part5 Collatz.RiseCapsShort.R3_522_Part6.rect_522_part6) (Collatz.RiseCapsFastR3.validBucketRect3_joinA Collatz.RiseCapsShort.R3_522_Part7.rect_522_part7 Collatz.RiseCapsShort.R3_522_Part8.rect_522_part8)))

theorem riseCap_3_522_539 : RiseCap.Valid 3 522 539 :=
  validBuckets3_to_valid (H := 5) (by decide)
    R3_522_Base.vb3_522_539_00 R3_522_Base.vb3_522_539_01 R3_522_Base.vb3_522_539_10 vb3_522_539_11

end Collatz.RiseCapsShort
