import Collatz.RiseCapsHighR2.ChainA002

/-!
# Zero-Mathlib Kernel Certificate `ChainA003` (R2 (247533, 247549) part 13/24: [101083, 110863])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainA003

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p13_0 : checkR2Turbo30Range 247533 247549 101083 101333 = true := by decide +kernel
private theorem c2_247533_p13_1 : checkR2Turbo30Range 247533 247549 101333 101583 = true := by decide +kernel
private theorem c2_247533_p13_2 : checkR2Turbo30Range 247533 247549 101583 101833 = true := by decide +kernel
private theorem c2_247533_p13_3 : checkR2Turbo30Range 247533 247549 101833 102083 = true := by decide +kernel
private theorem c2_247533_p13_4 : checkR2Turbo30Range 247533 247549 102083 102333 = true := by decide +kernel
private theorem c2_247533_p13_5 : checkR2Turbo30Range 247533 247549 102333 102583 = true := by decide +kernel
private theorem c2_247533_p13_6 : checkR2Turbo30Range 247533 247549 102583 102833 = true := by decide +kernel
private theorem c2_247533_p13_7 : checkR2Turbo30Range 247533 247549 102833 103083 = true := by decide +kernel
private theorem c2_247533_p13_8 : checkR2Turbo30Range 247533 247549 103083 103333 = true := by decide +kernel
private theorem c2_247533_p13_9 : checkR2Turbo30Range 247533 247549 103333 103583 = true := by decide +kernel
private theorem c2_247533_p13_10 : checkR2Turbo30Range 247533 247549 103583 103833 = true := by decide +kernel
private theorem c2_247533_p13_11 : checkR2Turbo30Range 247533 247549 103833 104083 = true := by decide +kernel
private theorem c2_247533_p13_12 : checkR2Turbo30Range 247533 247549 104083 104333 = true := by decide +kernel
private theorem c2_247533_p13_13 : checkR2Turbo30Range 247533 247549 104333 104583 = true := by decide +kernel
private theorem c2_247533_p13_14 : checkR2Turbo30Range 247533 247549 104583 104833 = true := by decide +kernel
private theorem c2_247533_p13_15 : checkR2Turbo30Range 247533 247549 104833 105083 = true := by decide +kernel
private theorem c2_247533_p13_16 : checkR2Turbo30Range 247533 247549 105083 105333 = true := by decide +kernel
private theorem c2_247533_p13_17 : checkR2Turbo30Range 247533 247549 105333 105583 = true := by decide +kernel
private theorem c2_247533_p13_18 : checkR2Turbo30Range 247533 247549 105583 105833 = true := by decide +kernel
private theorem c2_247533_p13_19 : checkR2Turbo30Range 247533 247549 105833 106083 = true := by decide +kernel
private theorem c2_247533_p13_20 : checkR2Turbo30Range 247533 247549 106083 106333 = true := by decide +kernel
private theorem c2_247533_p13_21 : checkR2Turbo30Range 247533 247549 106333 106583 = true := by decide +kernel
private theorem c2_247533_p13_22 : checkR2Turbo30Range 247533 247549 106583 106833 = true := by decide +kernel
private theorem c2_247533_p13_23 : checkR2Turbo30Range 247533 247549 106833 107083 = true := by decide +kernel
private theorem c2_247533_p13_24 : checkR2Turbo30Range 247533 247549 107083 107333 = true := by decide +kernel
private theorem c2_247533_p13_25 : checkR2Turbo30Range 247533 247549 107333 107583 = true := by decide +kernel
private theorem c2_247533_p13_26 : checkR2Turbo30Range 247533 247549 107583 107833 = true := by decide +kernel
private theorem c2_247533_p13_27 : checkR2Turbo30Range 247533 247549 107833 108083 = true := by decide +kernel
private theorem c2_247533_p13_28 : checkR2Turbo30Range 247533 247549 108083 108333 = true := by decide +kernel
private theorem c2_247533_p13_29 : checkR2Turbo30Range 247533 247549 108333 108583 = true := by decide +kernel
private theorem c2_247533_p13_30 : checkR2Turbo30Range 247533 247549 108583 108833 = true := by decide +kernel
private theorem c2_247533_p13_31 : checkR2Turbo30Range 247533 247549 108833 109083 = true := by decide +kernel
private theorem c2_247533_p13_32 : checkR2Turbo30Range 247533 247549 109083 109333 = true := by decide +kernel
private theorem c2_247533_p13_33 : checkR2Turbo30Range 247533 247549 109333 109583 = true := by decide +kernel
private theorem c2_247533_p13_34 : checkR2Turbo30Range 247533 247549 109583 109833 = true := by decide +kernel
private theorem c2_247533_p13_35 : checkR2Turbo30Range 247533 247549 109833 110083 = true := by decide +kernel
private theorem c2_247533_p13_36 : checkR2Turbo30Range 247533 247549 110083 110333 = true := by decide +kernel
private theorem c2_247533_p13_37 : checkR2Turbo30Range 247533 247549 110333 110583 = true := by decide +kernel
private theorem c2_247533_p13_38 : checkR2Turbo30Range 247533 247549 110583 110833 = true := by decide +kernel
private theorem c2_247533_p13_39 : checkR2Turbo30Range 247533 247549 110833 110863 = true := by decide +kernel
private theorem g2_247533_p13_0 : CertTurboRange2 247533 247549 101083 109083 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_0) (CertTurboRange2.leaf c2_247533_p13_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_2) (CertTurboRange2.leaf c2_247533_p13_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_4) (CertTurboRange2.leaf c2_247533_p13_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_6) (CertTurboRange2.leaf c2_247533_p13_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_8) (CertTurboRange2.leaf c2_247533_p13_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_10) (CertTurboRange2.leaf c2_247533_p13_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_12) (CertTurboRange2.leaf c2_247533_p13_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_14) (CertTurboRange2.leaf c2_247533_p13_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_16) (CertTurboRange2.leaf c2_247533_p13_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_18) (CertTurboRange2.leaf c2_247533_p13_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_20) (CertTurboRange2.leaf c2_247533_p13_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_22) (CertTurboRange2.leaf c2_247533_p13_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_24) (CertTurboRange2.leaf c2_247533_p13_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_26) (CertTurboRange2.leaf c2_247533_p13_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_28) (CertTurboRange2.leaf c2_247533_p13_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_30) (CertTurboRange2.leaf c2_247533_p13_31))))))
private theorem g2_247533_p13_32 : CertTurboRange2 247533 247549 109083 110863 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_32) (CertTurboRange2.leaf c2_247533_p13_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_34) (CertTurboRange2.leaf c2_247533_p13_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_36) (CertTurboRange2.leaf c2_247533_p13_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p13_38) (CertTurboRange2.leaf c2_247533_p13_39))))
theorem cert_r2_247533_p13 : CertTurboRange2 247533 247549 101083 110863 :=
  (CertTurboRange2.join g2_247533_p13_0 g2_247533_p13_32)

end Collatz.RiseCapsHighR2.ChainA003
