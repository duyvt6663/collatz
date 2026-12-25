import Collatz.RiseCapsHighR2.ChainA020

/-!
# Zero-Mathlib Kernel Certificate `ChainA021` (R2 (647476, 647493) part 61/78: [445320, 455065])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainA021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p61_0 : checkR2Turbo30Range 647476 647493 445320 445557 = true := by decide +kernel
private theorem c2_647476_p61_1 : checkR2Turbo30Range 647476 647493 445557 445794 = true := by decide +kernel
private theorem c2_647476_p61_2 : checkR2Turbo30Range 647476 647493 445794 446031 = true := by decide +kernel
private theorem c2_647476_p61_3 : checkR2Turbo30Range 647476 647493 446031 446269 = true := by decide +kernel
private theorem c2_647476_p61_4 : checkR2Turbo30Range 647476 647493 446269 446507 = true := by decide +kernel
private theorem c2_647476_p61_5 : checkR2Turbo30Range 647476 647493 446507 446745 = true := by decide +kernel
private theorem c2_647476_p61_6 : checkR2Turbo30Range 647476 647493 446745 446984 = true := by decide +kernel
private theorem c2_647476_p61_7 : checkR2Turbo30Range 647476 647493 446984 447223 = true := by decide +kernel
private theorem c2_647476_p61_8 : checkR2Turbo30Range 647476 647493 447223 447462 = true := by decide +kernel
private theorem c2_647476_p61_9 : checkR2Turbo30Range 647476 647493 447462 447701 = true := by decide +kernel
private theorem c2_647476_p61_10 : checkR2Turbo30Range 647476 647493 447701 447941 = true := by decide +kernel
private theorem c2_647476_p61_11 : checkR2Turbo30Range 647476 647493 447941 448181 = true := by decide +kernel
private theorem c2_647476_p61_12 : checkR2Turbo30Range 647476 647493 448181 448421 = true := by decide +kernel
private theorem c2_647476_p61_13 : checkR2Turbo30Range 647476 647493 448421 448662 = true := by decide +kernel
private theorem c2_647476_p61_14 : checkR2Turbo30Range 647476 647493 448662 448903 = true := by decide +kernel
private theorem c2_647476_p61_15 : checkR2Turbo30Range 647476 647493 448903 449144 = true := by decide +kernel
private theorem c2_647476_p61_16 : checkR2Turbo30Range 647476 647493 449144 449386 = true := by decide +kernel
private theorem c2_647476_p61_17 : checkR2Turbo30Range 647476 647493 449386 449628 = true := by decide +kernel
private theorem c2_647476_p61_18 : checkR2Turbo30Range 647476 647493 449628 449870 = true := by decide +kernel
private theorem c2_647476_p61_19 : checkR2Turbo30Range 647476 647493 449870 450112 = true := by decide +kernel
private theorem c2_647476_p61_20 : checkR2Turbo30Range 647476 647493 450112 450355 = true := by decide +kernel
private theorem c2_647476_p61_21 : checkR2Turbo30Range 647476 647493 450355 450598 = true := by decide +kernel
private theorem c2_647476_p61_22 : checkR2Turbo30Range 647476 647493 450598 450841 = true := by decide +kernel
private theorem c2_647476_p61_23 : checkR2Turbo30Range 647476 647493 450841 451085 = true := by decide +kernel
private theorem c2_647476_p61_24 : checkR2Turbo30Range 647476 647493 451085 451329 = true := by decide +kernel
private theorem c2_647476_p61_25 : checkR2Turbo30Range 647476 647493 451329 451573 = true := by decide +kernel
private theorem c2_647476_p61_26 : checkR2Turbo30Range 647476 647493 451573 451818 = true := by decide +kernel
private theorem c2_647476_p61_27 : checkR2Turbo30Range 647476 647493 451818 452063 = true := by decide +kernel
private theorem c2_647476_p61_28 : checkR2Turbo30Range 647476 647493 452063 452308 = true := by decide +kernel
private theorem c2_647476_p61_29 : checkR2Turbo30Range 647476 647493 452308 452553 = true := by decide +kernel
private theorem c2_647476_p61_30 : checkR2Turbo30Range 647476 647493 452553 452799 = true := by decide +kernel
private theorem c2_647476_p61_31 : checkR2Turbo30Range 647476 647493 452799 453045 = true := by decide +kernel
private theorem c2_647476_p61_32 : checkR2Turbo30Range 647476 647493 453045 453291 = true := by decide +kernel
private theorem c2_647476_p61_33 : checkR2Turbo30Range 647476 647493 453291 453538 = true := by decide +kernel
private theorem c2_647476_p61_34 : checkR2Turbo30Range 647476 647493 453538 453785 = true := by decide +kernel
private theorem c2_647476_p61_35 : checkR2Turbo30Range 647476 647493 453785 454032 = true := by decide +kernel
private theorem c2_647476_p61_36 : checkR2Turbo30Range 647476 647493 454032 454280 = true := by decide +kernel
private theorem c2_647476_p61_37 : checkR2Turbo30Range 647476 647493 454280 454528 = true := by decide +kernel
private theorem c2_647476_p61_38 : checkR2Turbo30Range 647476 647493 454528 454776 = true := by decide +kernel
private theorem c2_647476_p61_39 : checkR2Turbo30Range 647476 647493 454776 455025 = true := by decide +kernel
private theorem c2_647476_p61_40 : checkR2Turbo30Range 647476 647493 455025 455065 = true := by decide +kernel
private theorem g2_647476_p61_0 : CertTurboRange2 647476 647493 445320 453045 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_0) (CertTurboRange2.leaf c2_647476_p61_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_2) (CertTurboRange2.leaf c2_647476_p61_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_4) (CertTurboRange2.leaf c2_647476_p61_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_6) (CertTurboRange2.leaf c2_647476_p61_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_8) (CertTurboRange2.leaf c2_647476_p61_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_10) (CertTurboRange2.leaf c2_647476_p61_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_12) (CertTurboRange2.leaf c2_647476_p61_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_14) (CertTurboRange2.leaf c2_647476_p61_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_16) (CertTurboRange2.leaf c2_647476_p61_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_18) (CertTurboRange2.leaf c2_647476_p61_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_20) (CertTurboRange2.leaf c2_647476_p61_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_22) (CertTurboRange2.leaf c2_647476_p61_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_24) (CertTurboRange2.leaf c2_647476_p61_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_26) (CertTurboRange2.leaf c2_647476_p61_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_28) (CertTurboRange2.leaf c2_647476_p61_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_30) (CertTurboRange2.leaf c2_647476_p61_31))))))
private theorem g2_647476_p61_32 : CertTurboRange2 647476 647493 453045 455065 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_32) (CertTurboRange2.leaf c2_647476_p61_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_34) (CertTurboRange2.leaf c2_647476_p61_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_36) (CertTurboRange2.leaf c2_647476_p61_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p61_39) (CertTurboRange2.leaf c2_647476_p61_40)))))
theorem cert_r2_647476_p61 : CertTurboRange2 647476 647493 445320 455065 :=
  (CertTurboRange2.join g2_647476_p61_0 g2_647476_p61_32)

end Collatz.RiseCapsHighR2.ChainA021
