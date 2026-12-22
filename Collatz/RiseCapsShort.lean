import Collatz.RiseCapsFastR3
import Collatz.RiseCapsShort.ChainA114
import Collatz.RiseCapsShort.ChainB113
import Collatz.RiseCapsShort.ChainC113

/-!
# Hub Assembling Zero-Mathlib 3-Chain In-Kernel `riseCaps30` and `shortCaps` Certificates
-/

namespace Collatz.RiseCaps

open Collatz.RiseCapsKernel Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

theorem riseCap_2_54_58 : RiseCap.Valid 2 54 58 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_54_58)

theorem riseCap_2_123_128 : RiseCap.Valid 2 123 128 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_123_128)

theorem riseCap_2_315_322 : RiseCap.Valid 2 315 322 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_315_322)

theorem riseCap_2_504_514 : RiseCap.Valid 2 504 514 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_504_514)

theorem riseCap_2_807_819 : RiseCap.Valid 2 807 819 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_807_819)

theorem riseCap_2_835_842 : RiseCap.Valid 2 835 842 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainC024.cert_r2_leg_835_842)

theorem riseCap_2_1111_1120 : RiseCap.Valid 2 1111 1120 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainA022.cert_r2_leg_1111_1120)

theorem riseCap_2_1344_1352 : RiseCap.Valid 2 1344 1352 :=
  validRange2_to_valid (CertLegacyR2.sound Collatz.RiseCapsShort.ChainA022.cert_r2_leg_1344_1352)

theorem riseCap_2_2164_2174 : RiseCap.Valid 2 2164 2174 :=
  validRange2_to_valid (CertLegacyR2.sound (CertLegacyR2.join (CertLegacyR2.join Collatz.RiseCapsShort.ChainB024.cert_r2_leg_2164_p1 Collatz.RiseCapsShort.ChainA024.cert_r2_leg_2164_p2) (CertLegacyR2.join Collatz.RiseCapsShort.ChainC025.cert_r2_leg_2164_p3 (CertLegacyR2.join Collatz.RiseCapsShort.ChainB025.cert_r2_leg_2164_p4 Collatz.RiseCapsShort.ChainA025.cert_r2_leg_2164_p5))))

theorem riseCap_2_3485_3494 : RiseCap.Valid 2 3485 3494 :=
  validRange2_to_valid (CertLegacyR2.sound (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.join Collatz.RiseCapsShort.ChainC026.cert_r2_leg_3485_p1 Collatz.RiseCapsShort.ChainB026.cert_r2_leg_3485_p2) (CertLegacyR2.join Collatz.RiseCapsShort.ChainA026.cert_r2_leg_3485_p3 Collatz.RiseCapsShort.ChainC027.cert_r2_leg_3485_p4)) (CertLegacyR2.join (CertLegacyR2.join Collatz.RiseCapsShort.ChainB027.cert_r2_leg_3485_p5 Collatz.RiseCapsShort.ChainA027.cert_r2_leg_3485_p6) (CertLegacyR2.join Collatz.RiseCapsShort.ChainC028.cert_r2_leg_3485_p7 Collatz.RiseCapsShort.ChainB028.cert_r2_leg_3485_p8))))

theorem riseCap_2_54_59 : RiseCap.Valid 2 54 59 :=
  riseCap_mono_N_B riseCap_2_54_58 (by decide) (by decide)

theorem riseCap_2_83_131 : RiseCap.Valid 2 83 131 :=
  riseCap_mono_N_B riseCap_2_123_128 (by decide) (by decide)

theorem riseCap_2_315_323 : RiseCap.Valid 2 315 323 :=
  riseCap_mono_N_B riseCap_2_315_322 (by decide) (by decide)

theorem riseCap_2_1107_1120 : RiseCap.Valid 2 1107 1120 :=
  riseCap_mono_N_B riseCap_2_1111_1120 (by decide) (by decide)

theorem riseCap_2_1900_1915 : RiseCap.Valid 2 1900 1915 :=
  validRange2_to_valid (CertRange2.sound Collatz.RiseCapsShort.ChainC108.cert_r2_1900_p1)

theorem riseCap_2_4273_4292 : RiseCap.Valid 2 4273 4292 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainA087.cert_r2_4273_p1 Collatz.RiseCapsShort.ChainB087.cert_r2_4273_p2))

theorem riseCap_2_5613_5626 : RiseCap.Valid 2 5613 5626 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join Collatz.RiseCapsShort.ChainA109.cert_r2_5613_p1 (CertRange2.join Collatz.RiseCapsShort.ChainB109.cert_r2_5613_p2 Collatz.RiseCapsShort.ChainC109.cert_r2_5613_p3)))

theorem riseCap_2_6978_6997 : RiseCap.Valid 2 6978 6997 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC112.cert_r2_6978_p1 Collatz.RiseCapsShort.ChainB112.cert_r2_6978_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA112.cert_r2_6978_p3 Collatz.RiseCapsShort.ChainB113.cert_r2_6978_p4)))

theorem riseCap_2_9040_9054 : RiseCap.Valid 2 9040 9054 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB110.cert_r2_9040_p1 Collatz.RiseCapsShort.ChainC110.cert_r2_9040_p2) (CertRange2.join Collatz.RiseCapsShort.ChainB111.cert_r2_9040_p3 (CertRange2.join Collatz.RiseCapsShort.ChainA111.cert_r2_9040_p4 Collatz.RiseCapsShort.ChainC111.cert_r2_9040_p5))))

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA107.cert_r2_11665_p1 (CertRange2.join Collatz.RiseCapsShort.ChainB107.cert_r2_11665_p2 Collatz.RiseCapsShort.ChainC107.cert_r2_11665_p3)) (CertRange2.join Collatz.RiseCapsShort.ChainC106.cert_r2_11665_p4 (CertRange2.join Collatz.RiseCapsShort.ChainA108.cert_r2_11665_p5 Collatz.RiseCapsShort.ChainB108.cert_r2_11665_p6))))

theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA097.cert_r2_14558_p1 (CertRange2.join Collatz.RiseCapsShort.ChainA099.cert_r2_14558_p2 Collatz.RiseCapsShort.ChainC097.cert_r2_14558_p3)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA098.cert_r2_14558_p4 Collatz.RiseCapsShort.ChainB098.cert_r2_14558_p5) (CertRange2.join Collatz.RiseCapsShort.ChainB099.cert_r2_14558_p6 Collatz.RiseCapsShort.ChainC098.cert_r2_14558_p7))))

theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC104.cert_r2_17985_p1 Collatz.RiseCapsShort.ChainC103.cert_r2_17985_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA105.cert_r2_17985_p3 Collatz.RiseCapsShort.ChainB105.cert_r2_17985_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA104.cert_r2_17985_p5 Collatz.RiseCapsShort.ChainC105.cert_r2_17985_p6) (CertRange2.join Collatz.RiseCapsShort.ChainA106.cert_r2_17985_p7 (CertRange2.join Collatz.RiseCapsShort.ChainB104.cert_r2_17985_p8 Collatz.RiseCapsShort.ChainB106.cert_r2_17985_p9)))))

theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB101.cert_r2_24305_p1 (CertRange2.join Collatz.RiseCapsShort.ChainC099.cert_r2_24305_p2 Collatz.RiseCapsShort.ChainC101.cert_r2_24305_p3)) (CertRange2.join Collatz.RiseCapsShort.ChainA100.cert_r2_24305_p4 (CertRange2.join Collatz.RiseCapsShort.ChainA102.cert_r2_24305_p5 Collatz.RiseCapsShort.ChainB102.cert_r2_24305_p6))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB100.cert_r2_24305_p7 (CertRange2.join Collatz.RiseCapsShort.ChainC102.cert_r2_24305_p8 Collatz.RiseCapsShort.ChainC100.cert_r2_24305_p9)) (CertRange2.join Collatz.RiseCapsShort.ChainA103.cert_r2_24305_p10 (CertRange2.join Collatz.RiseCapsShort.ChainA101.cert_r2_24305_p11 Collatz.RiseCapsShort.ChainB103.cert_r2_24305_p12)))))

theorem riseCap_3_36_47 : RiseCap.Valid 3 36 47 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB029.cert_leg3_36_00)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB029.cert_leg3_36_01)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB029.cert_leg3_36_10)
    (CertLegacySlice3.sound (CertLegacySlice3.join (CertLegacySlice3.join Collatz.RiseCapsShort.ChainA032.cert_leg3_36_11_p0 Collatz.RiseCapsShort.ChainB032.cert_leg3_36_11_p1) (CertLegacySlice3.join Collatz.RiseCapsShort.ChainA033.cert_leg3_36_11_p2 Collatz.RiseCapsShort.ChainB033.cert_leg3_36_11_p3)))

theorem riseCap_3_49_60 : RiseCap.Valid 3 49 60 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainA029.cert_leg3_49_00)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainA029.cert_leg3_49_01)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainA029.cert_leg3_49_10)
    (CertLegacySlice3.sound (CertLegacySlice3.join (CertLegacySlice3.join Collatz.RiseCapsShort.ChainC033.cert_leg3_49_11_p0 Collatz.RiseCapsShort.ChainA034.cert_leg3_49_11_p1) (CertLegacySlice3.join Collatz.RiseCapsShort.ChainB034.cert_leg3_49_11_p2 Collatz.RiseCapsShort.ChainC034.cert_leg3_49_11_p3)))

theorem riseCap_3_79_88 : RiseCap.Valid 3 79 88 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainC030.cert_leg3_79_00)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainC030.cert_leg3_79_01)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainC030.cert_leg3_79_10)
    (CertLegacySlice3.sound (CertLegacySlice3.join (CertLegacySlice3.join Collatz.RiseCapsShort.ChainA035.cert_leg3_79_11_p0 Collatz.RiseCapsShort.ChainB035.cert_leg3_79_11_p1) (CertLegacySlice3.join Collatz.RiseCapsShort.ChainC035.cert_leg3_79_11_p2 Collatz.RiseCapsShort.ChainA036.cert_leg3_79_11_p3)))

theorem riseCap_3_86_95 : RiseCap.Valid 3 86 95 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB030.cert_leg3_86_00)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB030.cert_leg3_86_01)
    (CertLegacySlice3.sound Collatz.RiseCapsShort.ChainB030.cert_leg3_86_10)
    (CertLegacySlice3.sound (CertLegacySlice3.join (CertLegacySlice3.join Collatz.RiseCapsShort.ChainB036.cert_leg3_86_11_p0 Collatz.RiseCapsShort.ChainC036.cert_leg3_86_11_p1) (CertLegacySlice3.join Collatz.RiseCapsShort.ChainA037.cert_leg3_86_11_p2 Collatz.RiseCapsShort.ChainB037.cert_leg3_86_11_p3)))

theorem riseCap_3_47_60 : RiseCap.Valid 3 47 60 :=
  riseCap_mono_N_B riseCap_3_49_60 (by decide) (by decide)

theorem riseCap_3_82_95 : RiseCap.Valid 3 82 95 :=
  riseCap_mono_N_B riseCap_3_86_95 (by decide) (by decide)

private theorem tab_122_135 : ValidTablesRange3 122 135 0 122 := CertTables3.sound Collatz.RiseCapsShort.ChainC037.cert_tab_122_135

theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainC037.cert_sl3_122_135_00)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainC037.cert_sl3_122_135_01)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainC037.cert_sl3_122_135_10)
    (CertSlice3.sound tab_122_135 Collatz.RiseCapsShort.ChainC037.cert_sl3_122_135_11)

end Collatz.RiseCaps

namespace Collatz.RiseCapsShort

open Collatz.RiseCaps Collatz.RiseCapsKernel Collatz.RiseCapsFastR2 Collatz.RiseCapsFastR3

theorem riseCap_2_23446_23458 : RiseCap.Valid 2 23446 23458 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA089.cert_r2_23446_p1 Collatz.RiseCapsShort.ChainC087.cert_r2_23446_p2) (CertRange2.join Collatz.RiseCapsShort.ChainC089.cert_r2_23446_p3 (CertRange2.join Collatz.RiseCapsShort.ChainB088.cert_r2_23446_p4 Collatz.RiseCapsShort.ChainB090.cert_r2_23446_p5))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA088.cert_r2_23446_p6 (CertRange2.join Collatz.RiseCapsShort.ChainA090.cert_r2_23446_p7 Collatz.RiseCapsShort.ChainC088.cert_r2_23446_p8)) (CertRange2.join Collatz.RiseCapsShort.ChainC090.cert_r2_23446_p9 (CertRange2.join Collatz.RiseCapsShort.ChainB089.cert_r2_23446_p10 Collatz.RiseCapsShort.ChainB091.cert_r2_23446_p11)))))

private theorem sub2_37763_0 : CertRange2 37763 37775 0 33567 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA091.cert_r2_37763_p1 Collatz.RiseCapsShort.ChainC091.cert_r2_37763_p2) (CertRange2.join Collatz.RiseCapsShort.ChainB092.cert_r2_37763_p3 Collatz.RiseCapsShort.ChainA092.cert_r2_37763_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC092.cert_r2_37763_p5 Collatz.RiseCapsShort.ChainB093.cert_r2_37763_p6) (CertRange2.join Collatz.RiseCapsShort.ChainA093.cert_r2_37763_p7 Collatz.RiseCapsShort.ChainC093.cert_r2_37763_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB094.cert_r2_37763_p9 Collatz.RiseCapsShort.ChainB097.cert_r2_37763_p10) (CertRange2.join Collatz.RiseCapsShort.ChainA094.cert_r2_37763_p11 Collatz.RiseCapsShort.ChainC094.cert_r2_37763_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB095.cert_r2_37763_p13 Collatz.RiseCapsShort.ChainA095.cert_r2_37763_p14) (CertRange2.join Collatz.RiseCapsShort.ChainC095.cert_r2_37763_p15 Collatz.RiseCapsShort.ChainB096.cert_r2_37763_p16))))
private theorem sub2_37763_16 : CertRange2 37763 37775 33567 37763 := (CertRange2.join Collatz.RiseCapsShort.ChainA096.cert_r2_37763_p17 Collatz.RiseCapsShort.ChainC096.cert_r2_37763_p18)
theorem riseCap_2_37763_37775 : RiseCap.Valid 2 37763 37775 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_37763_0 sub2_37763_16))

private theorem sub2_60821_0 : CertRange2 60821 60836 0 34755 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB056.cert_r2_60821_p1 Collatz.RiseCapsShort.ChainA056.cert_r2_60821_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA054.cert_r2_60821_p3 Collatz.RiseCapsShort.ChainC056.cert_r2_60821_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB057.cert_r2_60821_p5 Collatz.RiseCapsShort.ChainA057.cert_r2_60821_p6) (CertRange2.join Collatz.RiseCapsShort.ChainC057.cert_r2_60821_p7 Collatz.RiseCapsShort.ChainB058.cert_r2_60821_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC054.cert_r2_60821_p9 Collatz.RiseCapsShort.ChainA058.cert_r2_60821_p10) (CertRange2.join Collatz.RiseCapsShort.ChainC058.cert_r2_60821_p11 Collatz.RiseCapsShort.ChainB059.cert_r2_60821_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA059.cert_r2_60821_p13 Collatz.RiseCapsShort.ChainC059.cert_r2_60821_p14) (CertRange2.join Collatz.RiseCapsShort.ChainB055.cert_r2_60821_p15 Collatz.RiseCapsShort.ChainB060.cert_r2_60821_p16))))
private theorem sub2_60821_16 : CertRange2 60821 60836 34755 60821 := (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA060.cert_r2_60821_p17 (CertRange2.join Collatz.RiseCapsShort.ChainC060.cert_r2_60821_p18 Collatz.RiseCapsShort.ChainB061.cert_r2_60821_p19)) (CertRange2.join Collatz.RiseCapsShort.ChainA055.cert_r2_60821_p20 (CertRange2.join Collatz.RiseCapsShort.ChainA061.cert_r2_60821_p21 Collatz.RiseCapsShort.ChainC061.cert_r2_60821_p22))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB062.cert_r2_60821_p23 (CertRange2.join Collatz.RiseCapsShort.ChainA062.cert_r2_60821_p24 Collatz.RiseCapsShort.ChainC062.cert_r2_60821_p25)) (CertRange2.join Collatz.RiseCapsShort.ChainC055.cert_r2_60821_p26 (CertRange2.join Collatz.RiseCapsShort.ChainB063.cert_r2_60821_p27 Collatz.RiseCapsShort.ChainA063.cert_r2_60821_p28))))
theorem riseCap_2_60821_60836 : RiseCap.Valid 2 60821 60836 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_60821_0 sub2_60821_16))

private theorem sub2_97951_0 : CertRange2 97951 97965 0 34827 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB039.cert_r2_97951_p1 Collatz.RiseCapsShort.ChainC049.cert_r2_97951_p2) (CertRange2.join Collatz.RiseCapsShort.ChainC039.cert_r2_97951_p3 Collatz.RiseCapsShort.ChainB040.cert_r2_97951_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB050.cert_r2_97951_p5 Collatz.RiseCapsShort.ChainA040.cert_r2_97951_p6) (CertRange2.join Collatz.RiseCapsShort.ChainC040.cert_r2_97951_p7 Collatz.RiseCapsShort.ChainB041.cert_r2_97951_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA050.cert_r2_97951_p9 Collatz.RiseCapsShort.ChainA041.cert_r2_97951_p10) (CertRange2.join Collatz.RiseCapsShort.ChainC041.cert_r2_97951_p11 Collatz.RiseCapsShort.ChainC050.cert_r2_97951_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB042.cert_r2_97951_p13 Collatz.RiseCapsShort.ChainA042.cert_r2_97951_p14) (CertRange2.join Collatz.RiseCapsShort.ChainB051.cert_r2_97951_p15 Collatz.RiseCapsShort.ChainC042.cert_r2_97951_p16))))
private theorem sub2_97951_16 : CertRange2 97951 97965 34827 69654 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB043.cert_r2_97951_p17 Collatz.RiseCapsShort.ChainA051.cert_r2_97951_p18) (CertRange2.join Collatz.RiseCapsShort.ChainA043.cert_r2_97951_p19 Collatz.RiseCapsShort.ChainC043.cert_r2_97951_p20)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC051.cert_r2_97951_p21 Collatz.RiseCapsShort.ChainB044.cert_r2_97951_p22) (CertRange2.join Collatz.RiseCapsShort.ChainA044.cert_r2_97951_p23 Collatz.RiseCapsShort.ChainC044.cert_r2_97951_p24))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB052.cert_r2_97951_p25 Collatz.RiseCapsShort.ChainB045.cert_r2_97951_p26) (CertRange2.join Collatz.RiseCapsShort.ChainA045.cert_r2_97951_p27 Collatz.RiseCapsShort.ChainA052.cert_r2_97951_p28)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC045.cert_r2_97951_p29 Collatz.RiseCapsShort.ChainB046.cert_r2_97951_p30) (CertRange2.join Collatz.RiseCapsShort.ChainC052.cert_r2_97951_p31 Collatz.RiseCapsShort.ChainA046.cert_r2_97951_p32))))
private theorem sub2_97951_32 : CertRange2 97951 97965 69654 97951 := (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC046.cert_r2_97951_p33 (CertRange2.join Collatz.RiseCapsShort.ChainB053.cert_r2_97951_p34 Collatz.RiseCapsShort.ChainB047.cert_r2_97951_p35)) (CertRange2.join Collatz.RiseCapsShort.ChainA047.cert_r2_97951_p36 (CertRange2.join Collatz.RiseCapsShort.ChainA053.cert_r2_97951_p37 Collatz.RiseCapsShort.ChainC047.cert_r2_97951_p38))) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB048.cert_r2_97951_p39 (CertRange2.join Collatz.RiseCapsShort.ChainA048.cert_r2_97951_p40 Collatz.RiseCapsShort.ChainC053.cert_r2_97951_p41)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC048.cert_r2_97951_p42 Collatz.RiseCapsShort.ChainB049.cert_r2_97951_p43) (CertRange2.join Collatz.RiseCapsShort.ChainB054.cert_r2_97951_p44 Collatz.RiseCapsShort.ChainA049.cert_r2_97951_p45))))
theorem riseCap_2_97951_97965 : RiseCap.Valid 2 97951 97965 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join sub2_97951_0 (CertRange2.join sub2_97951_16 sub2_97951_32)))

private theorem sub2_151960_0 : CertRange2 151960 151978 0 34734 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC063.cert_r2_151960_p1 Collatz.RiseCapsShort.ChainB064.cert_r2_151960_p2) (CertRange2.join Collatz.RiseCapsShort.ChainA064.cert_r2_151960_p3 Collatz.RiseCapsShort.ChainC083.cert_r2_151960_p4)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC064.cert_r2_151960_p5 Collatz.RiseCapsShort.ChainB065.cert_r2_151960_p6) (CertRange2.join Collatz.RiseCapsShort.ChainA065.cert_r2_151960_p7 Collatz.RiseCapsShort.ChainC065.cert_r2_151960_p8))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB066.cert_r2_151960_p9 Collatz.RiseCapsShort.ChainA066.cert_r2_151960_p10) (CertRange2.join Collatz.RiseCapsShort.ChainB084.cert_r2_151960_p11 Collatz.RiseCapsShort.ChainC066.cert_r2_151960_p12)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB067.cert_r2_151960_p13 Collatz.RiseCapsShort.ChainA067.cert_r2_151960_p14) (CertRange2.join Collatz.RiseCapsShort.ChainC067.cert_r2_151960_p15 Collatz.RiseCapsShort.ChainB068.cert_r2_151960_p16))))
private theorem sub2_151960_16 : CertRange2 151960 151978 34734 69467 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA068.cert_r2_151960_p17 Collatz.RiseCapsShort.ChainA084.cert_r2_151960_p18) (CertRange2.join Collatz.RiseCapsShort.ChainC068.cert_r2_151960_p19 Collatz.RiseCapsShort.ChainB069.cert_r2_151960_p20)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA069.cert_r2_151960_p21 Collatz.RiseCapsShort.ChainC069.cert_r2_151960_p22) (CertRange2.join Collatz.RiseCapsShort.ChainB070.cert_r2_151960_p23 Collatz.RiseCapsShort.ChainA070.cert_r2_151960_p24))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC084.cert_r2_151960_p25 Collatz.RiseCapsShort.ChainC070.cert_r2_151960_p26) (CertRange2.join Collatz.RiseCapsShort.ChainB071.cert_r2_151960_p27 Collatz.RiseCapsShort.ChainA071.cert_r2_151960_p28)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC071.cert_r2_151960_p29 Collatz.RiseCapsShort.ChainB072.cert_r2_151960_p30) (CertRange2.join Collatz.RiseCapsShort.ChainA072.cert_r2_151960_p31 Collatz.RiseCapsShort.ChainB085.cert_r2_151960_p32))))
private theorem sub2_151960_32 : CertRange2 151960 151978 69467 104201 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC072.cert_r2_151960_p33 Collatz.RiseCapsShort.ChainB073.cert_r2_151960_p34) (CertRange2.join Collatz.RiseCapsShort.ChainA073.cert_r2_151960_p35 Collatz.RiseCapsShort.ChainC073.cert_r2_151960_p36)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB074.cert_r2_151960_p37 Collatz.RiseCapsShort.ChainA074.cert_r2_151960_p38) (CertRange2.join Collatz.RiseCapsShort.ChainA085.cert_r2_151960_p39 Collatz.RiseCapsShort.ChainC074.cert_r2_151960_p40))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB075.cert_r2_151960_p41 Collatz.RiseCapsShort.ChainA075.cert_r2_151960_p42) (CertRange2.join Collatz.RiseCapsShort.ChainC075.cert_r2_151960_p43 Collatz.RiseCapsShort.ChainB076.cert_r2_151960_p44)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA076.cert_r2_151960_p45 Collatz.RiseCapsShort.ChainC085.cert_r2_151960_p46) (CertRange2.join Collatz.RiseCapsShort.ChainC076.cert_r2_151960_p47 Collatz.RiseCapsShort.ChainB077.cert_r2_151960_p48))))
private theorem sub2_151960_48 : CertRange2 151960 151978 104201 138935 := (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainA077.cert_r2_151960_p49 Collatz.RiseCapsShort.ChainC077.cert_r2_151960_p50) (CertRange2.join Collatz.RiseCapsShort.ChainB078.cert_r2_151960_p51 Collatz.RiseCapsShort.ChainA078.cert_r2_151960_p52)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB086.cert_r2_151960_p53 Collatz.RiseCapsShort.ChainC078.cert_r2_151960_p54) (CertRange2.join Collatz.RiseCapsShort.ChainB079.cert_r2_151960_p55 Collatz.RiseCapsShort.ChainA079.cert_r2_151960_p56))) (CertRange2.join (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC079.cert_r2_151960_p57 Collatz.RiseCapsShort.ChainB080.cert_r2_151960_p58) (CertRange2.join Collatz.RiseCapsShort.ChainA080.cert_r2_151960_p59 Collatz.RiseCapsShort.ChainA086.cert_r2_151960_p60)) (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainC080.cert_r2_151960_p61 Collatz.RiseCapsShort.ChainB081.cert_r2_151960_p62) (CertRange2.join Collatz.RiseCapsShort.ChainA081.cert_r2_151960_p63 Collatz.RiseCapsShort.ChainC081.cert_r2_151960_p64))))
private theorem sub2_151960_64 : CertRange2 151960 151978 138935 151960 := (CertRange2.join (CertRange2.join Collatz.RiseCapsShort.ChainB082.cert_r2_151960_p65 (CertRange2.join Collatz.RiseCapsShort.ChainA082.cert_r2_151960_p66 Collatz.RiseCapsShort.ChainC086.cert_r2_151960_p67)) (CertRange2.join Collatz.RiseCapsShort.ChainC082.cert_r2_151960_p68 (CertRange2.join Collatz.RiseCapsShort.ChainB083.cert_r2_151960_p69 Collatz.RiseCapsShort.ChainA083.cert_r2_151960_p70)))
theorem riseCap_2_151960_151978 : RiseCap.Valid 2 151960 151978 :=
  validRange2_to_valid (CertRange2.sound (CertRange2.join (CertRange2.join sub2_151960_0 sub2_151960_16) (CertRange2.join sub2_151960_32 (CertRange2.join sub2_151960_48 sub2_151960_64))))

private theorem tab_203_216 : ValidTablesRange3 203 216 0 203 := CertTables3.sound Collatz.RiseCapsShort.ChainA028.cert_tab_203_216

theorem riseCap_3_203_216 : RiseCap.Valid 3 203 216 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainA028.cert_rect_203_216_00))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainA028.cert_rect_203_216_01))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound Collatz.RiseCapsShort.ChainA028.cert_rect_203_216_10))
    (validBucketRect3_to_slice (by decide) tab_203_216 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA113.cert_r3_203_b0_r0 Collatz.RiseCapsShort.ChainC113.cert_r3_203_b1_r1) (CertRect3.joinA Collatz.RiseCapsShort.ChainA114.cert_r3_203_b2_r2 Collatz.RiseCapsShort.ChainA039.cert_r3_203_b3_r3)) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA039.cert_r3_203_b3_r4 Collatz.RiseCapsShort.ChainA110.cert_r3_203_b4_r5) (CertRect3.joinA Collatz.RiseCapsShort.ChainA110.cert_r3_203_b4_r6 Collatz.RiseCapsShort.ChainA110.cert_r3_203_b4_r7)))))

private theorem tab_325_340 : ValidTablesRange3 325 340 0 325 := CertTables3.sound Collatz.RiseCapsShort.ChainA021.cert_tab_325_340

theorem riseCap_3_325_340 : RiseCap.Valid 3 325 340 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA021.cert_rect_325_340_00))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA021.cert_rect_325_340_01))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound Collatz.RiseCapsShort.ChainA021.cert_rect_325_340_10))
    (validBucketRect3_to_slice (by decide) tab_325_340 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA030.cert_r3_325_r0_s0 Collatz.RiseCapsShort.ChainC031.cert_r3_325_r0_s1) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA031.cert_r3_325_r1_s0 Collatz.RiseCapsShort.ChainA038.cert_r3_325_r1_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainB031.cert_r3_325_r2_s0 Collatz.RiseCapsShort.ChainB038.cert_r3_325_r2_s1))) (CertRect3.joinA Collatz.RiseCapsShort.ChainC022.cert_r3_325_b3_r3 (CertRect3.joinA Collatz.RiseCapsShort.ChainC023.cert_r3_325_b4_r4 Collatz.RiseCapsShort.ChainA023.cert_r3_325_b5_r5))) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainC029.cert_r3_325_b6_r6 (CertRect3.joinA Collatz.RiseCapsShort.ChainC032.cert_r3_325_b7_r7 Collatz.RiseCapsShort.ChainB023.cert_r3_325_b8_r8)) (CertRect3.joinA Collatz.RiseCapsShort.ChainB023.cert_r3_325_b8_r9 (CertRect3.joinA Collatz.RiseCapsShort.ChainC038.cert_r3_325_b9_r10 Collatz.RiseCapsShort.ChainC038.cert_r3_325_b9_r11))))))

private theorem tab_522_539 : ValidTablesRange3 522 539 0 522 := CertTables3.sound Collatz.RiseCapsShort.ChainA001.cert_tab_522_539

theorem riseCap_3_522_539 : RiseCap.Valid 3 522 539 :=
  validBuckets3_to_valid (H := 5) (by decide)
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainA001.cert_rect_522_539_00))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainB001.cert_rect_522_539_01))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound Collatz.RiseCapsShort.ChainC001.cert_rect_522_539_10))
    (validBucketRect3_to_slice (by decide) tab_522_539 (CertRect3.sound (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA002.cert_r3_522_r0_s0 (CertRect3.joinS Collatz.RiseCapsShort.ChainC003.cert_r3_522_r0_s1 Collatz.RiseCapsShort.ChainC004.cert_r3_522_r0_s2)) (CertRect3.joinS Collatz.RiseCapsShort.ChainA004.cert_r3_522_r1_s0 (CertRect3.joinS Collatz.RiseCapsShort.ChainB004.cert_r3_522_r1_s1 Collatz.RiseCapsShort.ChainC005.cert_r3_522_r1_s2))) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA005.cert_r3_522_r2_s0 (CertRect3.joinS Collatz.RiseCapsShort.ChainB005.cert_r3_522_r2_s1 Collatz.RiseCapsShort.ChainB018.cert_r3_522_r2_s2)) (CertRect3.joinS Collatz.RiseCapsShort.ChainC006.cert_r3_522_r3_s0 (CertRect3.joinS Collatz.RiseCapsShort.ChainA006.cert_r3_522_r3_s1 Collatz.RiseCapsShort.ChainC019.cert_r3_522_r3_s2)))) (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainB006.cert_r3_522_r4_s0 (CertRect3.joinS Collatz.RiseCapsShort.ChainB019.cert_r3_522_r4_s1 Collatz.RiseCapsShort.ChainA019.cert_r3_522_r4_s2)) (CertRect3.joinS Collatz.RiseCapsShort.ChainB002.cert_r3_522_r5_s0 Collatz.RiseCapsShort.ChainC002.cert_r3_522_r5_s1)) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainA003.cert_r3_522_r6_s0 Collatz.RiseCapsShort.ChainC007.cert_r3_522_r6_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainA007.cert_r3_522_r7_s0 Collatz.RiseCapsShort.ChainB007.cert_r3_522_r7_s1)))) (CertRect3.joinA (CertRect3.joinA (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainC008.cert_r3_522_r8_s0 Collatz.RiseCapsShort.ChainC020.cert_r3_522_r8_s1) (CertRect3.joinS Collatz.RiseCapsShort.ChainB020.cert_r3_522_r9_s0 Collatz.RiseCapsShort.ChainA020.cert_r3_522_r9_s1)) (CertRect3.joinA (CertRect3.joinS Collatz.RiseCapsShort.ChainC021.cert_r3_522_r10_s0 Collatz.RiseCapsShort.ChainB022.cert_r3_522_r10_s1) Collatz.RiseCapsShort.ChainB003.cert_r3_522_b11_r11)) (CertRect3.joinA (CertRect3.joinA Collatz.RiseCapsShort.ChainA008.cert_r3_522_b12_r12 Collatz.RiseCapsShort.ChainB021.cert_r3_522_b13_r13) (CertRect3.joinA Collatz.RiseCapsShort.ChainB008.cert_r3_522_b14_r14 Collatz.RiseCapsShort.ChainB008.cert_r3_522_b14_r15))))))

end Collatz.RiseCapsShort
