import Collatz.RiseCapsHighR2.ChainE019

/-!
# Zero-Mathlib Kernel Certificate `ChainE020` (R2 (647476, 647493) part 59/78: [426210, 435703])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainE020

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p59_0 : checkR2Turbo30Range 647476 647493 426210 426426 = true := by decide +kernel
private theorem c2_647476_p59_1 : checkR2Turbo30Range 647476 647493 426426 426643 = true := by decide +kernel
private theorem c2_647476_p59_2 : checkR2Turbo30Range 647476 647493 426643 426860 = true := by decide +kernel
private theorem c2_647476_p59_3 : checkR2Turbo30Range 647476 647493 426860 427077 = true := by decide +kernel
private theorem c2_647476_p59_4 : checkR2Turbo30Range 647476 647493 427077 427294 = true := by decide +kernel
private theorem c2_647476_p59_5 : checkR2Turbo30Range 647476 647493 427294 427512 = true := by decide +kernel
private theorem c2_647476_p59_6 : checkR2Turbo30Range 647476 647493 427512 427730 = true := by decide +kernel
private theorem c2_647476_p59_7 : checkR2Turbo30Range 647476 647493 427730 427948 = true := by decide +kernel
private theorem c2_647476_p59_8 : checkR2Turbo30Range 647476 647493 427948 428166 = true := by decide +kernel
private theorem c2_647476_p59_9 : checkR2Turbo30Range 647476 647493 428166 428384 = true := by decide +kernel
private theorem c2_647476_p59_10 : checkR2Turbo30Range 647476 647493 428384 428603 = true := by decide +kernel
private theorem c2_647476_p59_11 : checkR2Turbo30Range 647476 647493 428603 428822 = true := by decide +kernel
private theorem c2_647476_p59_12 : checkR2Turbo30Range 647476 647493 428822 429041 = true := by decide +kernel
private theorem c2_647476_p59_13 : checkR2Turbo30Range 647476 647493 429041 429260 = true := by decide +kernel
private theorem c2_647476_p59_14 : checkR2Turbo30Range 647476 647493 429260 429479 = true := by decide +kernel
private theorem c2_647476_p59_15 : checkR2Turbo30Range 647476 647493 429479 429699 = true := by decide +kernel
private theorem c2_647476_p59_16 : checkR2Turbo30Range 647476 647493 429699 429919 = true := by decide +kernel
private theorem c2_647476_p59_17 : checkR2Turbo30Range 647476 647493 429919 430139 = true := by decide +kernel
private theorem c2_647476_p59_18 : checkR2Turbo30Range 647476 647493 430139 430359 = true := by decide +kernel
private theorem c2_647476_p59_19 : checkR2Turbo30Range 647476 647493 430359 430580 = true := by decide +kernel
private theorem c2_647476_p59_20 : checkR2Turbo30Range 647476 647493 430580 430801 = true := by decide +kernel
private theorem c2_647476_p59_21 : checkR2Turbo30Range 647476 647493 430801 431022 = true := by decide +kernel
private theorem c2_647476_p59_22 : checkR2Turbo30Range 647476 647493 431022 431243 = true := by decide +kernel
private theorem c2_647476_p59_23 : checkR2Turbo30Range 647476 647493 431243 431464 = true := by decide +kernel
private theorem c2_647476_p59_24 : checkR2Turbo30Range 647476 647493 431464 431686 = true := by decide +kernel
private theorem c2_647476_p59_25 : checkR2Turbo30Range 647476 647493 431686 431908 = true := by decide +kernel
private theorem c2_647476_p59_26 : checkR2Turbo30Range 647476 647493 431908 432130 = true := by decide +kernel
private theorem c2_647476_p59_27 : checkR2Turbo30Range 647476 647493 432130 432352 = true := by decide +kernel
private theorem c2_647476_p59_28 : checkR2Turbo30Range 647476 647493 432352 432575 = true := by decide +kernel
private theorem c2_647476_p59_29 : checkR2Turbo30Range 647476 647493 432575 432798 = true := by decide +kernel
private theorem c2_647476_p59_30 : checkR2Turbo30Range 647476 647493 432798 433021 = true := by decide +kernel
private theorem c2_647476_p59_31 : checkR2Turbo30Range 647476 647493 433021 433244 = true := by decide +kernel
private theorem c2_647476_p59_32 : checkR2Turbo30Range 647476 647493 433244 433468 = true := by decide +kernel
private theorem c2_647476_p59_33 : checkR2Turbo30Range 647476 647493 433468 433692 = true := by decide +kernel
private theorem c2_647476_p59_34 : checkR2Turbo30Range 647476 647493 433692 433916 = true := by decide +kernel
private theorem c2_647476_p59_35 : checkR2Turbo30Range 647476 647493 433916 434140 = true := by decide +kernel
private theorem c2_647476_p59_36 : checkR2Turbo30Range 647476 647493 434140 434364 = true := by decide +kernel
private theorem c2_647476_p59_37 : checkR2Turbo30Range 647476 647493 434364 434589 = true := by decide +kernel
private theorem c2_647476_p59_38 : checkR2Turbo30Range 647476 647493 434589 434814 = true := by decide +kernel
private theorem c2_647476_p59_39 : checkR2Turbo30Range 647476 647493 434814 435039 = true := by decide +kernel
private theorem c2_647476_p59_40 : checkR2Turbo30Range 647476 647493 435039 435264 = true := by decide +kernel
private theorem c2_647476_p59_41 : checkR2Turbo30Range 647476 647493 435264 435490 = true := by decide +kernel
private theorem c2_647476_p59_42 : checkR2Turbo30Range 647476 647493 435490 435703 = true := by decide +kernel
private theorem g2_647476_p59_0 : CertTurboRange2 647476 647493 426210 433244 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_0) (CertTurboRange2.leaf c2_647476_p59_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_2) (CertTurboRange2.leaf c2_647476_p59_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_4) (CertTurboRange2.leaf c2_647476_p59_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_6) (CertTurboRange2.leaf c2_647476_p59_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_8) (CertTurboRange2.leaf c2_647476_p59_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_10) (CertTurboRange2.leaf c2_647476_p59_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_12) (CertTurboRange2.leaf c2_647476_p59_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_14) (CertTurboRange2.leaf c2_647476_p59_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_16) (CertTurboRange2.leaf c2_647476_p59_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_18) (CertTurboRange2.leaf c2_647476_p59_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_20) (CertTurboRange2.leaf c2_647476_p59_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_22) (CertTurboRange2.leaf c2_647476_p59_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_24) (CertTurboRange2.leaf c2_647476_p59_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_26) (CertTurboRange2.leaf c2_647476_p59_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_28) (CertTurboRange2.leaf c2_647476_p59_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_30) (CertTurboRange2.leaf c2_647476_p59_31))))))
private theorem g2_647476_p59_32 : CertTurboRange2 647476 647493 433244 435703 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_32) (CertTurboRange2.leaf c2_647476_p59_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_35) (CertTurboRange2.leaf c2_647476_p59_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_37) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_38) (CertTurboRange2.leaf c2_647476_p59_39))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_40) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p59_41) (CertTurboRange2.leaf c2_647476_p59_42)))))
theorem cert_r2_647476_p59 : CertTurboRange2 647476 647493 426210 435703 :=
  (CertTurboRange2.join g2_647476_p59_0 g2_647476_p59_32)

end Collatz.RiseCapsHighR2.ChainE020
