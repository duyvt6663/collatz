import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainA001` (R2 (247533, 247549) part 1/24: [0, 7541])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainA001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p1_0 : checkR2Turbo30Range 247533 247549 0 193 = true := by decide +kernel
private theorem c2_247533_p1_1 : checkR2Turbo30Range 247533 247549 193 387 = true := by decide +kernel
private theorem c2_247533_p1_2 : checkR2Turbo30Range 247533 247549 387 581 = true := by decide +kernel
private theorem c2_247533_p1_3 : checkR2Turbo30Range 247533 247549 581 775 = true := by decide +kernel
private theorem c2_247533_p1_4 : checkR2Turbo30Range 247533 247549 775 969 = true := by decide +kernel
private theorem c2_247533_p1_5 : checkR2Turbo30Range 247533 247549 969 1163 = true := by decide +kernel
private theorem c2_247533_p1_6 : checkR2Turbo30Range 247533 247549 1163 1357 = true := by decide +kernel
private theorem c2_247533_p1_7 : checkR2Turbo30Range 247533 247549 1357 1551 = true := by decide +kernel
private theorem c2_247533_p1_8 : checkR2Turbo30Range 247533 247549 1551 1746 = true := by decide +kernel
private theorem c2_247533_p1_9 : checkR2Turbo30Range 247533 247549 1746 1941 = true := by decide +kernel
private theorem c2_247533_p1_10 : checkR2Turbo30Range 247533 247549 1941 2136 = true := by decide +kernel
private theorem c2_247533_p1_11 : checkR2Turbo30Range 247533 247549 2136 2331 = true := by decide +kernel
private theorem c2_247533_p1_12 : checkR2Turbo30Range 247533 247549 2331 2526 = true := by decide +kernel
private theorem c2_247533_p1_13 : checkR2Turbo30Range 247533 247549 2526 2721 = true := by decide +kernel
private theorem c2_247533_p1_14 : checkR2Turbo30Range 247533 247549 2721 2917 = true := by decide +kernel
private theorem c2_247533_p1_15 : checkR2Turbo30Range 247533 247549 2917 3113 = true := by decide +kernel
private theorem c2_247533_p1_16 : checkR2Turbo30Range 247533 247549 3113 3309 = true := by decide +kernel
private theorem c2_247533_p1_17 : checkR2Turbo30Range 247533 247549 3309 3505 = true := by decide +kernel
private theorem c2_247533_p1_18 : checkR2Turbo30Range 247533 247549 3505 3701 = true := by decide +kernel
private theorem c2_247533_p1_19 : checkR2Turbo30Range 247533 247549 3701 3897 = true := by decide +kernel
private theorem c2_247533_p1_20 : checkR2Turbo30Range 247533 247549 3897 4094 = true := by decide +kernel
private theorem c2_247533_p1_21 : checkR2Turbo30Range 247533 247549 4094 4291 = true := by decide +kernel
private theorem c2_247533_p1_22 : checkR2Turbo30Range 247533 247549 4291 4488 = true := by decide +kernel
private theorem c2_247533_p1_23 : checkR2Turbo30Range 247533 247549 4488 4685 = true := by decide +kernel
private theorem c2_247533_p1_24 : checkR2Turbo30Range 247533 247549 4685 4882 = true := by decide +kernel
private theorem c2_247533_p1_25 : checkR2Turbo30Range 247533 247549 4882 5079 = true := by decide +kernel
private theorem c2_247533_p1_26 : checkR2Turbo30Range 247533 247549 5079 5276 = true := by decide +kernel
private theorem c2_247533_p1_27 : checkR2Turbo30Range 247533 247549 5276 5474 = true := by decide +kernel
private theorem c2_247533_p1_28 : checkR2Turbo30Range 247533 247549 5474 5672 = true := by decide +kernel
private theorem c2_247533_p1_29 : checkR2Turbo30Range 247533 247549 5672 5870 = true := by decide +kernel
private theorem c2_247533_p1_30 : checkR2Turbo30Range 247533 247549 5870 6068 = true := by decide +kernel
private theorem c2_247533_p1_31 : checkR2Turbo30Range 247533 247549 6068 6266 = true := by decide +kernel
private theorem c2_247533_p1_32 : checkR2Turbo30Range 247533 247549 6266 6464 = true := by decide +kernel
private theorem c2_247533_p1_33 : checkR2Turbo30Range 247533 247549 6464 6663 = true := by decide +kernel
private theorem c2_247533_p1_34 : checkR2Turbo30Range 247533 247549 6663 6862 = true := by decide +kernel
private theorem c2_247533_p1_35 : checkR2Turbo30Range 247533 247549 6862 7061 = true := by decide +kernel
private theorem c2_247533_p1_36 : checkR2Turbo30Range 247533 247549 7061 7260 = true := by decide +kernel
private theorem c2_247533_p1_37 : checkR2Turbo30Range 247533 247549 7260 7459 = true := by decide +kernel
private theorem c2_247533_p1_38 : checkR2Turbo30Range 247533 247549 7459 7541 = true := by decide +kernel
private theorem g2_247533_p1_0 : CertTurboRange2 247533 247549 0 6266 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_0) (CertTurboRange2.leaf c2_247533_p1_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_2) (CertTurboRange2.leaf c2_247533_p1_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_4) (CertTurboRange2.leaf c2_247533_p1_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_6) (CertTurboRange2.leaf c2_247533_p1_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_8) (CertTurboRange2.leaf c2_247533_p1_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_10) (CertTurboRange2.leaf c2_247533_p1_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_12) (CertTurboRange2.leaf c2_247533_p1_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_14) (CertTurboRange2.leaf c2_247533_p1_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_16) (CertTurboRange2.leaf c2_247533_p1_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_18) (CertTurboRange2.leaf c2_247533_p1_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_20) (CertTurboRange2.leaf c2_247533_p1_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_22) (CertTurboRange2.leaf c2_247533_p1_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_24) (CertTurboRange2.leaf c2_247533_p1_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_26) (CertTurboRange2.leaf c2_247533_p1_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_28) (CertTurboRange2.leaf c2_247533_p1_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_30) (CertTurboRange2.leaf c2_247533_p1_31))))))
private theorem g2_247533_p1_32 : CertTurboRange2 247533 247549 6266 7541 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_33) (CertTurboRange2.leaf c2_247533_p1_34))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_35) (CertTurboRange2.leaf c2_247533_p1_36)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p1_37) (CertTurboRange2.leaf c2_247533_p1_38))))
theorem cert_r2_247533_p1 : CertTurboRange2 247533 247549 0 7541 :=
  (CertTurboRange2.join g2_247533_p1_0 g2_247533_p1_32)

end Collatz.RiseCapsHighR2.ChainA001
