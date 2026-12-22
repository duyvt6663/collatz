import Collatz.RiseCapsFastR3
import Collatz.RiseCapsShort.ChainA093
import Collatz.RiseCapsShort.ChainB094

/-!
# Hub Assembling Zero-Mathlib 2-Chain In-Kernel `shortCaps` and `riseCaps30` Certificates
-/

namespace Collatz.RiseCaps

open Collatz.RiseCapsKernel Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

theorem riseCap_2_1900_1915 : RiseCap.Valid 2 1900 1915 :=
  validRange2_to_valid (CertRange2.sound Collatz.RiseCapsShort.ChainB093.cert_r2_1900_p1)

theorem riseCap_2_4273_4292 : RiseCap.Valid 2 4273 4292 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainA093.cert_r2_4273_p1 Collatz.RiseCapsShort.ChainA092.cert_r2_4273_p2))

theorem riseCap_2_5613_5626 : RiseCap.Valid 2 5613 5626 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainA090.cert_r2_5613_p1 Collatz.RiseCapsShort.ChainB090.cert_r2_5613_p2))

theorem riseCap_2_6978_6997 : RiseCap.Valid 2 6978 6997 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainB091.cert_r2_6978_p1 (CertRange2.join Collatz.RiseCapsShort.ChainA091.cert_r2_6978_p2 Collatz.RiseCapsShort.ChainB092.cert_r2_6978_p3)))

theorem riseCap_2_9040_9054 : RiseCap.Valid 2 9040 9054 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainA077.cert_r2_9040_p1 (CertRange2.join Collatz.RiseCapsShort.ChainB076.cert_r2_9040_p2 Collatz.RiseCapsShort.ChainB077.cert_r2_9040_p3)))

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB085.cert_r2_11665_p1 Collatz.RiseCapsShort.ChainA086.cert_r2_11665_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA085.cert_r2_11665_p3 Collatz.RiseCapsShort.ChainB086.cert_r2_11665_p4)))

theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA087.cert_r2_14558_p1 Collatz.RiseCapsShort.ChainB088.cert_r2_14558_p2) (CertRange2.join Collatz.RiseCapsShort.ChainB087.cert_r2_14558_p3 (CertRange2.join Collatz.RiseCapsShort.ChainA089.cert_r2_14558_p4 Collatz.RiseCapsShort.ChainA088.cert_r2_14558_p5))))

theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA078.cert_r2_17985_p1 (CertRange2.join Collatz.RiseCapsShort.ChainB079.cert_r2_17985_p2 Collatz.RiseCapsShort.ChainA080.cert_r2_17985_p3)) (CertRange2.join Collatz.RiseCapsShort.ChainB078.cert_r2_17985_p4 (CertRange2.join Collatz.RiseCapsShort.ChainA079.cert_r2_17985_p5 Collatz.RiseCapsShort.ChainB080.cert_r2_17985_p6))))

theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA073.cert_r2_24305_p1 Collatz.RiseCapsShort.ChainB073.cert_r2_24305_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA074.cert_r2_24305_p3 Collatz.RiseCapsShort.ChainB074.cert_r2_24305_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB072.cert_r2_24305_p5 Collatz.RiseCapsShort.ChainA075.cert_r2_24305_p6) (CertRange2.join Collatz.RiseCapsShort.ChainB075.cert_r2_24305_p7 Collatz.RiseCapsShort.ChainA076.cert_r2_24305_p8))))

private theorem tab_122_135 : ValidTablesRange3 122 135 0 122 := CertTables3.sound Collatz.RiseCapsShort.ChainB089.cert_tab_122_135

theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainB089.cert_sl3_122_135_00)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainB089.cert_sl3_122_135_01)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainB089.cert_sl3_122_135_10)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainB089.cert_sl3_122_135_11)

end Collatz.RiseCaps

namespace Collatz.RiseCapsShort

open Collatz.RiseCaps Collatz.RiseCapsKernel Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

theorem riseCap_2_23446_23458 : RiseCap.Valid 2 23446 23458 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA081.cert_r2_23446_p1 Collatz.RiseCapsShort.ChainB081.cert_r2_23446_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA084.cert_r2_23446_p3 Collatz.RiseCapsShort.ChainA082.cert_r2_23446_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB082.cert_r2_23446_p5 Collatz.RiseCapsShort.ChainB084.cert_r2_23446_p6) (CertRange2.join Collatz.RiseCapsShort.ChainA083.cert_r2_23446_p7 Collatz.RiseCapsShort.ChainB083.cert_r2_23446_p8))))

theorem riseCap_2_37763_37775 : RiseCap.Valid 2 37763 37775 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB066.cert_r2_37763_p1 (CertRange2.join Collatz.RiseCapsShort.ChainA067.cert_r2_37763_p2 Collatz.RiseCapsShort.ChainB067.cert_r2_37763_p3)) (CertRange2.join Collatz.RiseCapsShort.ChainA068.cert_r2_37763_p4 (CertRange2.join Collatz.RiseCapsShort.ChainB068.cert_r2_37763_p5 Collatz.RiseCapsShort.ChainA069.cert_r2_37763_p6))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA072.cert_r2_37763_p7 (CertRange2.join Collatz.RiseCapsShort.ChainB069.cert_r2_37763_p8 Collatz.RiseCapsShort.ChainA070.cert_r2_37763_p9)) (CertRange2.join Collatz.RiseCapsShort.ChainB070.cert_r2_37763_p10 (CertRange2.join Collatz.RiseCapsShort.ChainA071.cert_r2_37763_p11 Collatz.RiseCapsShort.ChainB071.cert_r2_37763_p12)))))

private theorem sub2_60821_0 : CertRange2 60821 60836 0 51218 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA058.cert_r2_60821_p1 Collatz.RiseCapsShort.ChainB058.cert_r2_60821_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA059.cert_r2_60821_p3 Collatz.RiseCapsShort.ChainB059.cert_r2_60821_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA057.cert_r2_60821_p5 Collatz.RiseCapsShort.ChainA060.cert_r2_60821_p6) (CertRange2.join Collatz.RiseCapsShort.ChainB060.cert_r2_60821_p7 Collatz.RiseCapsShort.ChainA061.cert_r2_60821_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB061.cert_r2_60821_p9 Collatz.RiseCapsShort.ChainA062.cert_r2_60821_p10) (CertRange2.join Collatz.RiseCapsShort.ChainB062.cert_r2_60821_p11 Collatz.RiseCapsShort.ChainA063.cert_r2_60821_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB063.cert_r2_60821_p13 Collatz.RiseCapsShort.ChainA064.cert_r2_60821_p14) (CertRange2.join Collatz.RiseCapsShort.ChainB057.cert_r2_60821_p15 Collatz.RiseCapsShort.ChainB064.cert_r2_60821_p16))))
private theorem sub2_60821_16 : CertRange2 60821 60836 51218 60821 := (CertRange2.join Collatz.RiseCapsShort.ChainA065.cert_r2_60821_p17 (CertRange2.join Collatz.RiseCapsShort.ChainB065.cert_r2_60821_p18 Collatz.RiseCapsShort.ChainA066.cert_r2_60821_p19))
theorem riseCap_2_60821_60836 : RiseCap.Valid 2 60821 60836 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_60821_0 sub2_60821_16))

private theorem sub2_97951_0 : CertRange2 97951 97965 0 52241 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB042.cert_r2_97951_p1 Collatz.RiseCapsShort.ChainA043.cert_r2_97951_p2) (CertRange2.join Collatz.RiseCapsShort.ChainB043.cert_r2_97951_p3 Collatz.RiseCapsShort.ChainA044.cert_r2_97951_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB044.cert_r2_97951_p5 Collatz.RiseCapsShort.ChainA045.cert_r2_97951_p6) (CertRange2.join Collatz.RiseCapsShort.ChainB045.cert_r2_97951_p7 Collatz.RiseCapsShort.ChainA046.cert_r2_97951_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB046.cert_r2_97951_p9 Collatz.RiseCapsShort.ChainA047.cert_r2_97951_p10) (CertRange2.join Collatz.RiseCapsShort.ChainB047.cert_r2_97951_p11 Collatz.RiseCapsShort.ChainA048.cert_r2_97951_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB048.cert_r2_97951_p13 Collatz.RiseCapsShort.ChainA049.cert_r2_97951_p14) (CertRange2.join Collatz.RiseCapsShort.ChainA042.cert_r2_97951_p15 Collatz.RiseCapsShort.ChainB049.cert_r2_97951_p16))))
private theorem sub2_97951_16 : CertRange2 97951 97965 52241 97951 := (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA050.cert_r2_97951_p17 (CertRange2.join Collatz.RiseCapsShort.ChainB050.cert_r2_97951_p18 Collatz.RiseCapsShort.ChainA051.cert_r2_97951_p19)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB051.cert_r2_97951_p20 Collatz.RiseCapsShort.ChainA052.cert_r2_97951_p21) (CertRange2.join Collatz.RiseCapsShort.ChainB052.cert_r2_97951_p22 Collatz.RiseCapsShort.ChainA053.cert_r2_97951_p23))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB053.cert_r2_97951_p24 (CertRange2.join Collatz.RiseCapsShort.ChainA054.cert_r2_97951_p25 Collatz.RiseCapsShort.ChainB054.cert_r2_97951_p26)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA055.cert_r2_97951_p27 Collatz.RiseCapsShort.ChainB055.cert_r2_97951_p28) (CertRange2.join Collatz.RiseCapsShort.ChainA056.cert_r2_97951_p29 Collatz.RiseCapsShort.ChainB056.cert_r2_97951_p30))))
theorem riseCap_2_97951_97965 : RiseCap.Valid 2 97951 97965 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_97951_0 sub2_97951_16))

private theorem sub2_151960_0 : CertRange2 151960 151978 0 52856 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA030.cert_r2_151960_p1 Collatz.RiseCapsShort.ChainA019.cert_r2_151960_p2) (CertRange2.join Collatz.RiseCapsShort.ChainB030.cert_r2_151960_p3 Collatz.RiseCapsShort.ChainB019.cert_r2_151960_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA031.cert_r2_151960_p5 Collatz.RiseCapsShort.ChainA020.cert_r2_151960_p6) (CertRange2.join Collatz.RiseCapsShort.ChainB031.cert_r2_151960_p7 Collatz.RiseCapsShort.ChainB020.cert_r2_151960_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA032.cert_r2_151960_p9 Collatz.RiseCapsShort.ChainA021.cert_r2_151960_p10) (CertRange2.join Collatz.RiseCapsShort.ChainB032.cert_r2_151960_p11 Collatz.RiseCapsShort.ChainB021.cert_r2_151960_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA033.cert_r2_151960_p13 Collatz.RiseCapsShort.ChainA022.cert_r2_151960_p14) (CertRange2.join Collatz.RiseCapsShort.ChainB033.cert_r2_151960_p15 Collatz.RiseCapsShort.ChainB022.cert_r2_151960_p16))))
private theorem sub2_151960_16 : CertRange2 151960 151978 52856 105711 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA034.cert_r2_151960_p17 Collatz.RiseCapsShort.ChainA023.cert_r2_151960_p18) (CertRange2.join Collatz.RiseCapsShort.ChainB034.cert_r2_151960_p19 Collatz.RiseCapsShort.ChainB023.cert_r2_151960_p20)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA035.cert_r2_151960_p21 Collatz.RiseCapsShort.ChainA024.cert_r2_151960_p22) (CertRange2.join Collatz.RiseCapsShort.ChainB035.cert_r2_151960_p23 Collatz.RiseCapsShort.ChainA036.cert_r2_151960_p24))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB024.cert_r2_151960_p25 Collatz.RiseCapsShort.ChainB036.cert_r2_151960_p26) (CertRange2.join Collatz.RiseCapsShort.ChainA025.cert_r2_151960_p27 Collatz.RiseCapsShort.ChainA037.cert_r2_151960_p28)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB025.cert_r2_151960_p29 Collatz.RiseCapsShort.ChainB037.cert_r2_151960_p30) (CertRange2.join Collatz.RiseCapsShort.ChainA026.cert_r2_151960_p31 Collatz.RiseCapsShort.ChainA038.cert_r2_151960_p32))))
private theorem sub2_151960_32 : CertRange2 151960 151978 105711 151960 := (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB026.cert_r2_151960_p33 (CertRange2.join Collatz.RiseCapsShort.ChainB038.cert_r2_151960_p34 Collatz.RiseCapsShort.ChainA027.cert_r2_151960_p35)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA039.cert_r2_151960_p36 Collatz.RiseCapsShort.ChainB027.cert_r2_151960_p37) (CertRange2.join Collatz.RiseCapsShort.ChainB039.cert_r2_151960_p38 Collatz.RiseCapsShort.ChainA028.cert_r2_151960_p39))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA040.cert_r2_151960_p40 (CertRange2.join Collatz.RiseCapsShort.ChainB028.cert_r2_151960_p41 Collatz.RiseCapsShort.ChainB040.cert_r2_151960_p42)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA029.cert_r2_151960_p43 Collatz.RiseCapsShort.ChainA041.cert_r2_151960_p44) (CertRange2.join Collatz.RiseCapsShort.ChainB029.cert_r2_151960_p45 Collatz.RiseCapsShort.ChainB041.cert_r2_151960_p46))))
theorem riseCap_2_151960_151978 : RiseCap.Valid 2 151960 151978 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_151960_0 (CertRange2.join sub2_151960_16 sub2_151960_32)))

private theorem tab_203_216 : ValidTablesRange3 203 216 0 203 := CertTables3.sound Collatz.RiseCapsShort.ChainB018.cert_tab_203_216

theorem riseCap_3_203_216 : RiseCap.Valid 3 203 216 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainB018.cert_rect_203_216_00))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainB018.cert_rect_203_216_01))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainB018.cert_rect_203_216_10))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA018.cert_r3_203_b0_r0 Collatz.RiseCapsShort.ChainA018.cert_r3_203_b0_r1) (CertRect3.joinA Collatz.RiseCapsShort.ChainA017.cert_r3_203_b1_r2 Collatz.RiseCapsShort.ChainA017.cert_r3_203_b1_r3)) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA017.cert_r3_203_b1_r4 Collatz.RiseCapsShort.ChainB094.cert_r3_203_b2_r5) (CertRect3.joinA Collatz.RiseCapsShort.ChainB094.cert_r3_203_b2_r6 Collatz.RiseCapsShort.ChainB094.cert_r3_203_b2_r7)))))

private theorem tab_325_340 : ValidTablesRange3 325 340 0 325 := CertTables3.sound Collatz.RiseCapsShort.ChainA014.cert_tab_325_340

theorem riseCap_3_325_340 : RiseCap.Valid 3 325 340 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA014.cert_rect_325_340_00))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA014.cert_rect_325_340_01))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA014.cert_rect_325_340_10))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainB014.cert_r3_325_b0_r0 (CertRect3.joinA Collatz.RiseCapsShort.ChainA015.cert_r3_325_b1_r1 Collatz.RiseCapsShort.ChainB015.cert_r3_325_b2_r2)) (CertRect3.joinA Collatz.RiseCapsShort.ChainA016.cert_r3_325_b3_r3 (CertRect3.joinA Collatz.RiseCapsShort.ChainB016.cert_r3_325_b4_r4 Collatz.RiseCapsShort.ChainB017.cert_r3_325_b5_r5))) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA013.cert_r3_325_b6_r6 (CertRect3.joinA Collatz.RiseCapsShort.ChainA013.cert_r3_325_b6_r7 Collatz.RiseCapsShort.ChainB013.cert_r3_325_b7_r8)) (CertRect3.joinA Collatz.RiseCapsShort.ChainB013.cert_r3_325_b7_r9 (CertRect3.joinA Collatz.RiseCapsShort.ChainB013.cert_r3_325_b7_r10 Collatz.RiseCapsShort.ChainB013.cert_r3_325_b7_r11))))))

private theorem tab_522_539 : ValidTablesRange3 522 539 0 522 := CertTables3.sound Collatz.RiseCapsShort.ChainB008.cert_tab_522_539

theorem riseCap_3_522_539 : RiseCap.Valid 3 522 539 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainB008.cert_rect_522_539_00))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainA008.cert_rect_522_539_01))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainB009.cert_rect_522_539_10))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA002.cert_r3_522_r0_s0 Collatz.RiseCapsShort.ChainA003.cert_r3_522_r0_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainB003.cert_r3_522_r1_s0 Collatz.RiseCapsShort.ChainB004.cert_r3_522_r1_s1)) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainB005.cert_r3_522_r2_s0 Collatz.RiseCapsShort.ChainA005.cert_r3_522_r2_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainB006.cert_r3_522_r3_s0 Collatz.RiseCapsShort.ChainA006.cert_r3_522_r3_s1))) (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainB007.cert_r3_522_r4_s0 Collatz.RiseCapsShort.ChainA009.cert_r3_522_r4_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainB010.cert_r3_522_r5_s0 Collatz.RiseCapsShort.ChainA010.cert_r3_522_r5_s1)) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainB011.cert_r3_522_r6_s0 Collatz.RiseCapsShort.ChainB012.cert_r3_522_r6_s1) Collatz.RiseCapsShort.ChainA001.cert_r3_522_b7_r7))) (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainB001.cert_r3_522_b8_r8 Collatz.RiseCapsShort.ChainA004.cert_r3_522_b9_r9) (CertRect3.joinA Collatz.RiseCapsShort.ChainA007.cert_r3_522_b10_r10 Collatz.RiseCapsShort.ChainA011.cert_r3_522_b11_r11)) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainB002.cert_r3_522_b12_r12 Collatz.RiseCapsShort.ChainB002.cert_r3_522_b12_r13) (CertRect3.joinA Collatz.RiseCapsShort.ChainA012.cert_r3_522_b13_r14 Collatz.RiseCapsShort.ChainA012.cert_r3_522_b13_r15))))))

end Collatz.RiseCapsShort
