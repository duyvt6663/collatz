import Collatz.RiseCapsHighR2.ChainB002

/-!
# Zero-Mathlib Kernel Certificate `ChainB003` (R2 (247533, 247549) part 14/24: [110863, 120934])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainB003

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p14_0 : checkR2Turbo30Range 247533 247549 110863 111113 = true := by decide +kernel
private theorem c2_247533_p14_1 : checkR2Turbo30Range 247533 247549 111113 111363 = true := by decide +kernel
private theorem c2_247533_p14_2 : checkR2Turbo30Range 247533 247549 111363 111613 = true := by decide +kernel
private theorem c2_247533_p14_3 : checkR2Turbo30Range 247533 247549 111613 111863 = true := by decide +kernel
private theorem c2_247533_p14_4 : checkR2Turbo30Range 247533 247549 111863 112113 = true := by decide +kernel
private theorem c2_247533_p14_5 : checkR2Turbo30Range 247533 247549 112113 112363 = true := by decide +kernel
private theorem c2_247533_p14_6 : checkR2Turbo30Range 247533 247549 112363 112613 = true := by decide +kernel
private theorem c2_247533_p14_7 : checkR2Turbo30Range 247533 247549 112613 112863 = true := by decide +kernel
private theorem c2_247533_p14_8 : checkR2Turbo30Range 247533 247549 112863 113113 = true := by decide +kernel
private theorem c2_247533_p14_9 : checkR2Turbo30Range 247533 247549 113113 113363 = true := by decide +kernel
private theorem c2_247533_p14_10 : checkR2Turbo30Range 247533 247549 113363 113613 = true := by decide +kernel
private theorem c2_247533_p14_11 : checkR2Turbo30Range 247533 247549 113613 113863 = true := by decide +kernel
private theorem c2_247533_p14_12 : checkR2Turbo30Range 247533 247549 113863 114113 = true := by decide +kernel
private theorem c2_247533_p14_13 : checkR2Turbo30Range 247533 247549 114113 114363 = true := by decide +kernel
private theorem c2_247533_p14_14 : checkR2Turbo30Range 247533 247549 114363 114613 = true := by decide +kernel
private theorem c2_247533_p14_15 : checkR2Turbo30Range 247533 247549 114613 114863 = true := by decide +kernel
private theorem c2_247533_p14_16 : checkR2Turbo30Range 247533 247549 114863 115113 = true := by decide +kernel
private theorem c2_247533_p14_17 : checkR2Turbo30Range 247533 247549 115113 115363 = true := by decide +kernel
private theorem c2_247533_p14_18 : checkR2Turbo30Range 247533 247549 115363 115613 = true := by decide +kernel
private theorem c2_247533_p14_19 : checkR2Turbo30Range 247533 247549 115613 115863 = true := by decide +kernel
private theorem c2_247533_p14_20 : checkR2Turbo30Range 247533 247549 115863 116113 = true := by decide +kernel
private theorem c2_247533_p14_21 : checkR2Turbo30Range 247533 247549 116113 116363 = true := by decide +kernel
private theorem c2_247533_p14_22 : checkR2Turbo30Range 247533 247549 116363 116613 = true := by decide +kernel
private theorem c2_247533_p14_23 : checkR2Turbo30Range 247533 247549 116613 116863 = true := by decide +kernel
private theorem c2_247533_p14_24 : checkR2Turbo30Range 247533 247549 116863 117113 = true := by decide +kernel
private theorem c2_247533_p14_25 : checkR2Turbo30Range 247533 247549 117113 117363 = true := by decide +kernel
private theorem c2_247533_p14_26 : checkR2Turbo30Range 247533 247549 117363 117613 = true := by decide +kernel
private theorem c2_247533_p14_27 : checkR2Turbo30Range 247533 247549 117613 117863 = true := by decide +kernel
private theorem c2_247533_p14_28 : checkR2Turbo30Range 247533 247549 117863 118113 = true := by decide +kernel
private theorem c2_247533_p14_29 : checkR2Turbo30Range 247533 247549 118113 118363 = true := by decide +kernel
private theorem c2_247533_p14_30 : checkR2Turbo30Range 247533 247549 118363 118613 = true := by decide +kernel
private theorem c2_247533_p14_31 : checkR2Turbo30Range 247533 247549 118613 118863 = true := by decide +kernel
private theorem c2_247533_p14_32 : checkR2Turbo30Range 247533 247549 118863 119113 = true := by decide +kernel
private theorem c2_247533_p14_33 : checkR2Turbo30Range 247533 247549 119113 119363 = true := by decide +kernel
private theorem c2_247533_p14_34 : checkR2Turbo30Range 247533 247549 119363 119613 = true := by decide +kernel
private theorem c2_247533_p14_35 : checkR2Turbo30Range 247533 247549 119613 119863 = true := by decide +kernel
private theorem c2_247533_p14_36 : checkR2Turbo30Range 247533 247549 119863 120113 = true := by decide +kernel
private theorem c2_247533_p14_37 : checkR2Turbo30Range 247533 247549 120113 120363 = true := by decide +kernel
private theorem c2_247533_p14_38 : checkR2Turbo30Range 247533 247549 120363 120613 = true := by decide +kernel
private theorem c2_247533_p14_39 : checkR2Turbo30Range 247533 247549 120613 120863 = true := by decide +kernel
private theorem c2_247533_p14_40 : checkR2Turbo30Range 247533 247549 120863 120934 = true := by decide +kernel
private theorem g2_247533_p14_0 : CertTurboRange2 247533 247549 110863 118863 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_0) (CertTurboRange2.leaf c2_247533_p14_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_2) (CertTurboRange2.leaf c2_247533_p14_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_4) (CertTurboRange2.leaf c2_247533_p14_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_6) (CertTurboRange2.leaf c2_247533_p14_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_8) (CertTurboRange2.leaf c2_247533_p14_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_10) (CertTurboRange2.leaf c2_247533_p14_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_12) (CertTurboRange2.leaf c2_247533_p14_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_14) (CertTurboRange2.leaf c2_247533_p14_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_16) (CertTurboRange2.leaf c2_247533_p14_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_18) (CertTurboRange2.leaf c2_247533_p14_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_20) (CertTurboRange2.leaf c2_247533_p14_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_22) (CertTurboRange2.leaf c2_247533_p14_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_24) (CertTurboRange2.leaf c2_247533_p14_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_26) (CertTurboRange2.leaf c2_247533_p14_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_28) (CertTurboRange2.leaf c2_247533_p14_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_30) (CertTurboRange2.leaf c2_247533_p14_31))))))
private theorem g2_247533_p14_32 : CertTurboRange2 247533 247549 118863 120934 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_32) (CertTurboRange2.leaf c2_247533_p14_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_34) (CertTurboRange2.leaf c2_247533_p14_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_36) (CertTurboRange2.leaf c2_247533_p14_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p14_39) (CertTurboRange2.leaf c2_247533_p14_40)))))
theorem cert_r2_247533_p14 : CertTurboRange2 247533 247549 110863 120934 :=
  (CertTurboRange2.join g2_247533_p14_0 g2_247533_p14_32)

end Collatz.RiseCapsHighR2.ChainB003
