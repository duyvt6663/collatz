import Collatz.RiseCapsHighR2.ChainD002

/-!
# Zero-Mathlib Kernel Certificate `ChainD003` (R2 (247533, 247549) part 16/24: [131323, 142062])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainD003

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p16_0 : checkR2Turbo30Range 247533 247549 131323 131573 = true := by decide +kernel
private theorem c2_247533_p16_1 : checkR2Turbo30Range 247533 247549 131573 131823 = true := by decide +kernel
private theorem c2_247533_p16_2 : checkR2Turbo30Range 247533 247549 131823 132073 = true := by decide +kernel
private theorem c2_247533_p16_3 : checkR2Turbo30Range 247533 247549 132073 132323 = true := by decide +kernel
private theorem c2_247533_p16_4 : checkR2Turbo30Range 247533 247549 132323 132573 = true := by decide +kernel
private theorem c2_247533_p16_5 : checkR2Turbo30Range 247533 247549 132573 132823 = true := by decide +kernel
private theorem c2_247533_p16_6 : checkR2Turbo30Range 247533 247549 132823 133073 = true := by decide +kernel
private theorem c2_247533_p16_7 : checkR2Turbo30Range 247533 247549 133073 133323 = true := by decide +kernel
private theorem c2_247533_p16_8 : checkR2Turbo30Range 247533 247549 133323 133573 = true := by decide +kernel
private theorem c2_247533_p16_9 : checkR2Turbo30Range 247533 247549 133573 133823 = true := by decide +kernel
private theorem c2_247533_p16_10 : checkR2Turbo30Range 247533 247549 133823 134073 = true := by decide +kernel
private theorem c2_247533_p16_11 : checkR2Turbo30Range 247533 247549 134073 134323 = true := by decide +kernel
private theorem c2_247533_p16_12 : checkR2Turbo30Range 247533 247549 134323 134573 = true := by decide +kernel
private theorem c2_247533_p16_13 : checkR2Turbo30Range 247533 247549 134573 134823 = true := by decide +kernel
private theorem c2_247533_p16_14 : checkR2Turbo30Range 247533 247549 134823 135073 = true := by decide +kernel
private theorem c2_247533_p16_15 : checkR2Turbo30Range 247533 247549 135073 135323 = true := by decide +kernel
private theorem c2_247533_p16_16 : checkR2Turbo30Range 247533 247549 135323 135573 = true := by decide +kernel
private theorem c2_247533_p16_17 : checkR2Turbo30Range 247533 247549 135573 135823 = true := by decide +kernel
private theorem c2_247533_p16_18 : checkR2Turbo30Range 247533 247549 135823 136073 = true := by decide +kernel
private theorem c2_247533_p16_19 : checkR2Turbo30Range 247533 247549 136073 136323 = true := by decide +kernel
private theorem c2_247533_p16_20 : checkR2Turbo30Range 247533 247549 136323 136573 = true := by decide +kernel
private theorem c2_247533_p16_21 : checkR2Turbo30Range 247533 247549 136573 136823 = true := by decide +kernel
private theorem c2_247533_p16_22 : checkR2Turbo30Range 247533 247549 136823 137073 = true := by decide +kernel
private theorem c2_247533_p16_23 : checkR2Turbo30Range 247533 247549 137073 137323 = true := by decide +kernel
private theorem c2_247533_p16_24 : checkR2Turbo30Range 247533 247549 137323 137573 = true := by decide +kernel
private theorem c2_247533_p16_25 : checkR2Turbo30Range 247533 247549 137573 137823 = true := by decide +kernel
private theorem c2_247533_p16_26 : checkR2Turbo30Range 247533 247549 137823 138073 = true := by decide +kernel
private theorem c2_247533_p16_27 : checkR2Turbo30Range 247533 247549 138073 138323 = true := by decide +kernel
private theorem c2_247533_p16_28 : checkR2Turbo30Range 247533 247549 138323 138573 = true := by decide +kernel
private theorem c2_247533_p16_29 : checkR2Turbo30Range 247533 247549 138573 138823 = true := by decide +kernel
private theorem c2_247533_p16_30 : checkR2Turbo30Range 247533 247549 138823 139073 = true := by decide +kernel
private theorem c2_247533_p16_31 : checkR2Turbo30Range 247533 247549 139073 139323 = true := by decide +kernel
private theorem c2_247533_p16_32 : checkR2Turbo30Range 247533 247549 139323 139573 = true := by decide +kernel
private theorem c2_247533_p16_33 : checkR2Turbo30Range 247533 247549 139573 139823 = true := by decide +kernel
private theorem c2_247533_p16_34 : checkR2Turbo30Range 247533 247549 139823 140073 = true := by decide +kernel
private theorem c2_247533_p16_35 : checkR2Turbo30Range 247533 247549 140073 140323 = true := by decide +kernel
private theorem c2_247533_p16_36 : checkR2Turbo30Range 247533 247549 140323 140573 = true := by decide +kernel
private theorem c2_247533_p16_37 : checkR2Turbo30Range 247533 247549 140573 140823 = true := by decide +kernel
private theorem c2_247533_p16_38 : checkR2Turbo30Range 247533 247549 140823 141073 = true := by decide +kernel
private theorem c2_247533_p16_39 : checkR2Turbo30Range 247533 247549 141073 141323 = true := by decide +kernel
private theorem c2_247533_p16_40 : checkR2Turbo30Range 247533 247549 141323 141573 = true := by decide +kernel
private theorem c2_247533_p16_41 : checkR2Turbo30Range 247533 247549 141573 141823 = true := by decide +kernel
private theorem c2_247533_p16_42 : checkR2Turbo30Range 247533 247549 141823 142062 = true := by decide +kernel
private theorem g2_247533_p16_0 : CertTurboRange2 247533 247549 131323 139323 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_0) (CertTurboRange2.leaf c2_247533_p16_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_2) (CertTurboRange2.leaf c2_247533_p16_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_4) (CertTurboRange2.leaf c2_247533_p16_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_6) (CertTurboRange2.leaf c2_247533_p16_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_8) (CertTurboRange2.leaf c2_247533_p16_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_10) (CertTurboRange2.leaf c2_247533_p16_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_12) (CertTurboRange2.leaf c2_247533_p16_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_14) (CertTurboRange2.leaf c2_247533_p16_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_16) (CertTurboRange2.leaf c2_247533_p16_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_18) (CertTurboRange2.leaf c2_247533_p16_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_20) (CertTurboRange2.leaf c2_247533_p16_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_22) (CertTurboRange2.leaf c2_247533_p16_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_24) (CertTurboRange2.leaf c2_247533_p16_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_26) (CertTurboRange2.leaf c2_247533_p16_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_28) (CertTurboRange2.leaf c2_247533_p16_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_30) (CertTurboRange2.leaf c2_247533_p16_31))))))
private theorem g2_247533_p16_32 : CertTurboRange2 247533 247549 139323 142062 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_32) (CertTurboRange2.leaf c2_247533_p16_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_35) (CertTurboRange2.leaf c2_247533_p16_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_37) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_38) (CertTurboRange2.leaf c2_247533_p16_39))) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_40) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p16_41) (CertTurboRange2.leaf c2_247533_p16_42)))))
theorem cert_r2_247533_p16 : CertTurboRange2 247533 247549 131323 142062 :=
  (CertTurboRange2.join g2_247533_p16_0 g2_247533_p16_32)

end Collatz.RiseCapsHighR2.ChainD003
