import Collatz.RiseCapsHighR2.ChainE001

/-!
# Zero-Mathlib Kernel Certificate `ChainE002` (R2 (247533, 247549) part 11/24: [82301, 91569])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainE002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p11_0 : checkR2Turbo30Range 247533 247549 82301 82551 = true := by decide +kernel
private theorem c2_247533_p11_1 : checkR2Turbo30Range 247533 247549 82551 82801 = true := by decide +kernel
private theorem c2_247533_p11_2 : checkR2Turbo30Range 247533 247549 82801 83051 = true := by decide +kernel
private theorem c2_247533_p11_3 : checkR2Turbo30Range 247533 247549 83051 83301 = true := by decide +kernel
private theorem c2_247533_p11_4 : checkR2Turbo30Range 247533 247549 83301 83551 = true := by decide +kernel
private theorem c2_247533_p11_5 : checkR2Turbo30Range 247533 247549 83551 83801 = true := by decide +kernel
private theorem c2_247533_p11_6 : checkR2Turbo30Range 247533 247549 83801 84051 = true := by decide +kernel
private theorem c2_247533_p11_7 : checkR2Turbo30Range 247533 247549 84051 84301 = true := by decide +kernel
private theorem c2_247533_p11_8 : checkR2Turbo30Range 247533 247549 84301 84551 = true := by decide +kernel
private theorem c2_247533_p11_9 : checkR2Turbo30Range 247533 247549 84551 84801 = true := by decide +kernel
private theorem c2_247533_p11_10 : checkR2Turbo30Range 247533 247549 84801 85051 = true := by decide +kernel
private theorem c2_247533_p11_11 : checkR2Turbo30Range 247533 247549 85051 85301 = true := by decide +kernel
private theorem c2_247533_p11_12 : checkR2Turbo30Range 247533 247549 85301 85551 = true := by decide +kernel
private theorem c2_247533_p11_13 : checkR2Turbo30Range 247533 247549 85551 85801 = true := by decide +kernel
private theorem c2_247533_p11_14 : checkR2Turbo30Range 247533 247549 85801 86051 = true := by decide +kernel
private theorem c2_247533_p11_15 : checkR2Turbo30Range 247533 247549 86051 86301 = true := by decide +kernel
private theorem c2_247533_p11_16 : checkR2Turbo30Range 247533 247549 86301 86551 = true := by decide +kernel
private theorem c2_247533_p11_17 : checkR2Turbo30Range 247533 247549 86551 86801 = true := by decide +kernel
private theorem c2_247533_p11_18 : checkR2Turbo30Range 247533 247549 86801 87051 = true := by decide +kernel
private theorem c2_247533_p11_19 : checkR2Turbo30Range 247533 247549 87051 87301 = true := by decide +kernel
private theorem c2_247533_p11_20 : checkR2Turbo30Range 247533 247549 87301 87551 = true := by decide +kernel
private theorem c2_247533_p11_21 : checkR2Turbo30Range 247533 247549 87551 87801 = true := by decide +kernel
private theorem c2_247533_p11_22 : checkR2Turbo30Range 247533 247549 87801 88051 = true := by decide +kernel
private theorem c2_247533_p11_23 : checkR2Turbo30Range 247533 247549 88051 88301 = true := by decide +kernel
private theorem c2_247533_p11_24 : checkR2Turbo30Range 247533 247549 88301 88551 = true := by decide +kernel
private theorem c2_247533_p11_25 : checkR2Turbo30Range 247533 247549 88551 88801 = true := by decide +kernel
private theorem c2_247533_p11_26 : checkR2Turbo30Range 247533 247549 88801 89051 = true := by decide +kernel
private theorem c2_247533_p11_27 : checkR2Turbo30Range 247533 247549 89051 89301 = true := by decide +kernel
private theorem c2_247533_p11_28 : checkR2Turbo30Range 247533 247549 89301 89551 = true := by decide +kernel
private theorem c2_247533_p11_29 : checkR2Turbo30Range 247533 247549 89551 89801 = true := by decide +kernel
private theorem c2_247533_p11_30 : checkR2Turbo30Range 247533 247549 89801 90051 = true := by decide +kernel
private theorem c2_247533_p11_31 : checkR2Turbo30Range 247533 247549 90051 90301 = true := by decide +kernel
private theorem c2_247533_p11_32 : checkR2Turbo30Range 247533 247549 90301 90551 = true := by decide +kernel
private theorem c2_247533_p11_33 : checkR2Turbo30Range 247533 247549 90551 90801 = true := by decide +kernel
private theorem c2_247533_p11_34 : checkR2Turbo30Range 247533 247549 90801 91051 = true := by decide +kernel
private theorem c2_247533_p11_35 : checkR2Turbo30Range 247533 247549 91051 91301 = true := by decide +kernel
private theorem c2_247533_p11_36 : checkR2Turbo30Range 247533 247549 91301 91551 = true := by decide +kernel
private theorem c2_247533_p11_37 : checkR2Turbo30Range 247533 247549 91551 91569 = true := by decide +kernel
private theorem g2_247533_p11_0 : CertTurboRange2 247533 247549 82301 90301 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_0) (CertTurboRange2.leaf c2_247533_p11_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_2) (CertTurboRange2.leaf c2_247533_p11_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_4) (CertTurboRange2.leaf c2_247533_p11_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_6) (CertTurboRange2.leaf c2_247533_p11_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_8) (CertTurboRange2.leaf c2_247533_p11_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_10) (CertTurboRange2.leaf c2_247533_p11_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_12) (CertTurboRange2.leaf c2_247533_p11_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_14) (CertTurboRange2.leaf c2_247533_p11_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_16) (CertTurboRange2.leaf c2_247533_p11_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_18) (CertTurboRange2.leaf c2_247533_p11_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_20) (CertTurboRange2.leaf c2_247533_p11_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_22) (CertTurboRange2.leaf c2_247533_p11_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_24) (CertTurboRange2.leaf c2_247533_p11_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_26) (CertTurboRange2.leaf c2_247533_p11_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_28) (CertTurboRange2.leaf c2_247533_p11_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_30) (CertTurboRange2.leaf c2_247533_p11_31))))))
private theorem g2_247533_p11_32 : CertTurboRange2 247533 247549 90301 91569 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_33) (CertTurboRange2.leaf c2_247533_p11_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p11_36) (CertTurboRange2.leaf c2_247533_p11_37))))
theorem cert_r2_247533_p11 : CertTurboRange2 247533 247549 82301 91569 :=
  (CertTurboRange2.join g2_247533_p11_0 g2_247533_p11_32)

end Collatz.RiseCapsHighR2.ChainE002
