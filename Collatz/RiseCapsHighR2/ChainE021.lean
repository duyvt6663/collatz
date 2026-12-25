import Collatz.RiseCapsHighR2.ChainE020

/-!
# Zero-Mathlib Kernel Certificate `ChainE021` (R2 (647476, 647493) part 65/78: [485122, 495435])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainE021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p65_0 : checkR2Turbo30Range 647476 647493 485122 485372 = true := by decide +kernel
private theorem c2_647476_p65_1 : checkR2Turbo30Range 647476 647493 485372 485622 = true := by decide +kernel
private theorem c2_647476_p65_2 : checkR2Turbo30Range 647476 647493 485622 485872 = true := by decide +kernel
private theorem c2_647476_p65_3 : checkR2Turbo30Range 647476 647493 485872 486122 = true := by decide +kernel
private theorem c2_647476_p65_4 : checkR2Turbo30Range 647476 647493 486122 486372 = true := by decide +kernel
private theorem c2_647476_p65_5 : checkR2Turbo30Range 647476 647493 486372 486622 = true := by decide +kernel
private theorem c2_647476_p65_6 : checkR2Turbo30Range 647476 647493 486622 486872 = true := by decide +kernel
private theorem c2_647476_p65_7 : checkR2Turbo30Range 647476 647493 486872 487122 = true := by decide +kernel
private theorem c2_647476_p65_8 : checkR2Turbo30Range 647476 647493 487122 487372 = true := by decide +kernel
private theorem c2_647476_p65_9 : checkR2Turbo30Range 647476 647493 487372 487622 = true := by decide +kernel
private theorem c2_647476_p65_10 : checkR2Turbo30Range 647476 647493 487622 487872 = true := by decide +kernel
private theorem c2_647476_p65_11 : checkR2Turbo30Range 647476 647493 487872 488122 = true := by decide +kernel
private theorem c2_647476_p65_12 : checkR2Turbo30Range 647476 647493 488122 488372 = true := by decide +kernel
private theorem c2_647476_p65_13 : checkR2Turbo30Range 647476 647493 488372 488622 = true := by decide +kernel
private theorem c2_647476_p65_14 : checkR2Turbo30Range 647476 647493 488622 488872 = true := by decide +kernel
private theorem c2_647476_p65_15 : checkR2Turbo30Range 647476 647493 488872 489122 = true := by decide +kernel
private theorem c2_647476_p65_16 : checkR2Turbo30Range 647476 647493 489122 489372 = true := by decide +kernel
private theorem c2_647476_p65_17 : checkR2Turbo30Range 647476 647493 489372 489622 = true := by decide +kernel
private theorem c2_647476_p65_18 : checkR2Turbo30Range 647476 647493 489622 489872 = true := by decide +kernel
private theorem c2_647476_p65_19 : checkR2Turbo30Range 647476 647493 489872 490122 = true := by decide +kernel
private theorem c2_647476_p65_20 : checkR2Turbo30Range 647476 647493 490122 490372 = true := by decide +kernel
private theorem c2_647476_p65_21 : checkR2Turbo30Range 647476 647493 490372 490622 = true := by decide +kernel
private theorem c2_647476_p65_22 : checkR2Turbo30Range 647476 647493 490622 490872 = true := by decide +kernel
private theorem c2_647476_p65_23 : checkR2Turbo30Range 647476 647493 490872 491122 = true := by decide +kernel
private theorem c2_647476_p65_24 : checkR2Turbo30Range 647476 647493 491122 491372 = true := by decide +kernel
private theorem c2_647476_p65_25 : checkR2Turbo30Range 647476 647493 491372 491622 = true := by decide +kernel
private theorem c2_647476_p65_26 : checkR2Turbo30Range 647476 647493 491622 491872 = true := by decide +kernel
private theorem c2_647476_p65_27 : checkR2Turbo30Range 647476 647493 491872 492122 = true := by decide +kernel
private theorem c2_647476_p65_28 : checkR2Turbo30Range 647476 647493 492122 492372 = true := by decide +kernel
private theorem c2_647476_p65_29 : checkR2Turbo30Range 647476 647493 492372 492622 = true := by decide +kernel
private theorem c2_647476_p65_30 : checkR2Turbo30Range 647476 647493 492622 492872 = true := by decide +kernel
private theorem c2_647476_p65_31 : checkR2Turbo30Range 647476 647493 492872 493122 = true := by decide +kernel
private theorem c2_647476_p65_32 : checkR2Turbo30Range 647476 647493 493122 493372 = true := by decide +kernel
private theorem c2_647476_p65_33 : checkR2Turbo30Range 647476 647493 493372 493622 = true := by decide +kernel
private theorem c2_647476_p65_34 : checkR2Turbo30Range 647476 647493 493622 493872 = true := by decide +kernel
private theorem c2_647476_p65_35 : checkR2Turbo30Range 647476 647493 493872 494122 = true := by decide +kernel
private theorem c2_647476_p65_36 : checkR2Turbo30Range 647476 647493 494122 494372 = true := by decide +kernel
private theorem c2_647476_p65_37 : checkR2Turbo30Range 647476 647493 494372 494622 = true := by decide +kernel
private theorem c2_647476_p65_38 : checkR2Turbo30Range 647476 647493 494622 494872 = true := by decide +kernel
private theorem c2_647476_p65_39 : checkR2Turbo30Range 647476 647493 494872 495122 = true := by decide +kernel
private theorem c2_647476_p65_40 : checkR2Turbo30Range 647476 647493 495122 495372 = true := by decide +kernel
private theorem c2_647476_p65_41 : checkR2Turbo30Range 647476 647493 495372 495435 = true := by decide +kernel
private theorem g2_647476_p65_0 : CertTurboRange2 647476 647493 485122 493122 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_0) (CertTurboRange2.leaf c2_647476_p65_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_2) (CertTurboRange2.leaf c2_647476_p65_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_4) (CertTurboRange2.leaf c2_647476_p65_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_6) (CertTurboRange2.leaf c2_647476_p65_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_8) (CertTurboRange2.leaf c2_647476_p65_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_10) (CertTurboRange2.leaf c2_647476_p65_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_12) (CertTurboRange2.leaf c2_647476_p65_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_14) (CertTurboRange2.leaf c2_647476_p65_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_16) (CertTurboRange2.leaf c2_647476_p65_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_18) (CertTurboRange2.leaf c2_647476_p65_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_20) (CertTurboRange2.leaf c2_647476_p65_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_22) (CertTurboRange2.leaf c2_647476_p65_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_24) (CertTurboRange2.leaf c2_647476_p65_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_26) (CertTurboRange2.leaf c2_647476_p65_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_28) (CertTurboRange2.leaf c2_647476_p65_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_30) (CertTurboRange2.leaf c2_647476_p65_31))))))
private theorem g2_647476_p65_32 : CertTurboRange2 647476 647493 493122 495435 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_32) (CertTurboRange2.leaf c2_647476_p65_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_35) (CertTurboRange2.leaf c2_647476_p65_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_37) (CertTurboRange2.leaf c2_647476_p65_38)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_39) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p65_40) (CertTurboRange2.leaf c2_647476_p65_41)))))
theorem cert_r2_647476_p65 : CertTurboRange2 647476 647493 485122 495435 :=
  (CertTurboRange2.join g2_647476_p65_0 g2_647476_p65_32)

end Collatz.RiseCapsHighR2.ChainE021
