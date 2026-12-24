import Collatz.RiseCapsHighR2.ChainD001

/-!
# Zero-Mathlib Kernel Certificate `ChainD002` (R2 (247533, 247549) part 10/24: [73261, 82301])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainD002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p10_0 : checkR2Turbo30Range 247533 247549 73261 73511 = true := by decide +kernel
private theorem c2_247533_p10_1 : checkR2Turbo30Range 247533 247549 73511 73761 = true := by decide +kernel
private theorem c2_247533_p10_2 : checkR2Turbo30Range 247533 247549 73761 74011 = true := by decide +kernel
private theorem c2_247533_p10_3 : checkR2Turbo30Range 247533 247549 74011 74261 = true := by decide +kernel
private theorem c2_247533_p10_4 : checkR2Turbo30Range 247533 247549 74261 74511 = true := by decide +kernel
private theorem c2_247533_p10_5 : checkR2Turbo30Range 247533 247549 74511 74761 = true := by decide +kernel
private theorem c2_247533_p10_6 : checkR2Turbo30Range 247533 247549 74761 75011 = true := by decide +kernel
private theorem c2_247533_p10_7 : checkR2Turbo30Range 247533 247549 75011 75261 = true := by decide +kernel
private theorem c2_247533_p10_8 : checkR2Turbo30Range 247533 247549 75261 75511 = true := by decide +kernel
private theorem c2_247533_p10_9 : checkR2Turbo30Range 247533 247549 75511 75761 = true := by decide +kernel
private theorem c2_247533_p10_10 : checkR2Turbo30Range 247533 247549 75761 76011 = true := by decide +kernel
private theorem c2_247533_p10_11 : checkR2Turbo30Range 247533 247549 76011 76261 = true := by decide +kernel
private theorem c2_247533_p10_12 : checkR2Turbo30Range 247533 247549 76261 76511 = true := by decide +kernel
private theorem c2_247533_p10_13 : checkR2Turbo30Range 247533 247549 76511 76761 = true := by decide +kernel
private theorem c2_247533_p10_14 : checkR2Turbo30Range 247533 247549 76761 77011 = true := by decide +kernel
private theorem c2_247533_p10_15 : checkR2Turbo30Range 247533 247549 77011 77261 = true := by decide +kernel
private theorem c2_247533_p10_16 : checkR2Turbo30Range 247533 247549 77261 77511 = true := by decide +kernel
private theorem c2_247533_p10_17 : checkR2Turbo30Range 247533 247549 77511 77761 = true := by decide +kernel
private theorem c2_247533_p10_18 : checkR2Turbo30Range 247533 247549 77761 78011 = true := by decide +kernel
private theorem c2_247533_p10_19 : checkR2Turbo30Range 247533 247549 78011 78261 = true := by decide +kernel
private theorem c2_247533_p10_20 : checkR2Turbo30Range 247533 247549 78261 78511 = true := by decide +kernel
private theorem c2_247533_p10_21 : checkR2Turbo30Range 247533 247549 78511 78761 = true := by decide +kernel
private theorem c2_247533_p10_22 : checkR2Turbo30Range 247533 247549 78761 79011 = true := by decide +kernel
private theorem c2_247533_p10_23 : checkR2Turbo30Range 247533 247549 79011 79261 = true := by decide +kernel
private theorem c2_247533_p10_24 : checkR2Turbo30Range 247533 247549 79261 79511 = true := by decide +kernel
private theorem c2_247533_p10_25 : checkR2Turbo30Range 247533 247549 79511 79761 = true := by decide +kernel
private theorem c2_247533_p10_26 : checkR2Turbo30Range 247533 247549 79761 80011 = true := by decide +kernel
private theorem c2_247533_p10_27 : checkR2Turbo30Range 247533 247549 80011 80261 = true := by decide +kernel
private theorem c2_247533_p10_28 : checkR2Turbo30Range 247533 247549 80261 80511 = true := by decide +kernel
private theorem c2_247533_p10_29 : checkR2Turbo30Range 247533 247549 80511 80761 = true := by decide +kernel
private theorem c2_247533_p10_30 : checkR2Turbo30Range 247533 247549 80761 81011 = true := by decide +kernel
private theorem c2_247533_p10_31 : checkR2Turbo30Range 247533 247549 81011 81261 = true := by decide +kernel
private theorem c2_247533_p10_32 : checkR2Turbo30Range 247533 247549 81261 81511 = true := by decide +kernel
private theorem c2_247533_p10_33 : checkR2Turbo30Range 247533 247549 81511 81761 = true := by decide +kernel
private theorem c2_247533_p10_34 : checkR2Turbo30Range 247533 247549 81761 82011 = true := by decide +kernel
private theorem c2_247533_p10_35 : checkR2Turbo30Range 247533 247549 82011 82261 = true := by decide +kernel
private theorem c2_247533_p10_36 : checkR2Turbo30Range 247533 247549 82261 82301 = true := by decide +kernel
private theorem g2_247533_p10_0 : CertTurboRange2 247533 247549 73261 81261 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_0) (CertTurboRange2.leaf c2_247533_p10_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_2) (CertTurboRange2.leaf c2_247533_p10_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_4) (CertTurboRange2.leaf c2_247533_p10_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_6) (CertTurboRange2.leaf c2_247533_p10_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_8) (CertTurboRange2.leaf c2_247533_p10_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_10) (CertTurboRange2.leaf c2_247533_p10_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_12) (CertTurboRange2.leaf c2_247533_p10_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_14) (CertTurboRange2.leaf c2_247533_p10_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_16) (CertTurboRange2.leaf c2_247533_p10_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_18) (CertTurboRange2.leaf c2_247533_p10_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_20) (CertTurboRange2.leaf c2_247533_p10_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_22) (CertTurboRange2.leaf c2_247533_p10_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_24) (CertTurboRange2.leaf c2_247533_p10_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_26) (CertTurboRange2.leaf c2_247533_p10_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_28) (CertTurboRange2.leaf c2_247533_p10_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_30) (CertTurboRange2.leaf c2_247533_p10_31))))))
private theorem g2_247533_p10_32 : CertTurboRange2 247533 247549 81261 82301 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_32) (CertTurboRange2.leaf c2_247533_p10_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p10_35) (CertTurboRange2.leaf c2_247533_p10_36))))
theorem cert_r2_247533_p10 : CertTurboRange2 247533 247549 73261 82301 :=
  (CertTurboRange2.join g2_247533_p10_0 g2_247533_p10_32)

end Collatz.RiseCapsHighR2.ChainD002
