import Collatz.RiseCapsHighR2.ChainB020

/-!
# Zero-Mathlib Kernel Certificate `ChainB021` (R2 (647476, 647493) part 62/78: [455065, 464943])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainB021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p62_0 : checkR2Turbo30Range 647476 647493 455065 455314 = true := by decide +kernel
private theorem c2_647476_p62_1 : checkR2Turbo30Range 647476 647493 455314 455563 = true := by decide +kernel
private theorem c2_647476_p62_2 : checkR2Turbo30Range 647476 647493 455563 455813 = true := by decide +kernel
private theorem c2_647476_p62_3 : checkR2Turbo30Range 647476 647493 455813 456063 = true := by decide +kernel
private theorem c2_647476_p62_4 : checkR2Turbo30Range 647476 647493 456063 456313 = true := by decide +kernel
private theorem c2_647476_p62_5 : checkR2Turbo30Range 647476 647493 456313 456563 = true := by decide +kernel
private theorem c2_647476_p62_6 : checkR2Turbo30Range 647476 647493 456563 456813 = true := by decide +kernel
private theorem c2_647476_p62_7 : checkR2Turbo30Range 647476 647493 456813 457063 = true := by decide +kernel
private theorem c2_647476_p62_8 : checkR2Turbo30Range 647476 647493 457063 457313 = true := by decide +kernel
private theorem c2_647476_p62_9 : checkR2Turbo30Range 647476 647493 457313 457563 = true := by decide +kernel
private theorem c2_647476_p62_10 : checkR2Turbo30Range 647476 647493 457563 457813 = true := by decide +kernel
private theorem c2_647476_p62_11 : checkR2Turbo30Range 647476 647493 457813 458063 = true := by decide +kernel
private theorem c2_647476_p62_12 : checkR2Turbo30Range 647476 647493 458063 458313 = true := by decide +kernel
private theorem c2_647476_p62_13 : checkR2Turbo30Range 647476 647493 458313 458563 = true := by decide +kernel
private theorem c2_647476_p62_14 : checkR2Turbo30Range 647476 647493 458563 458813 = true := by decide +kernel
private theorem c2_647476_p62_15 : checkR2Turbo30Range 647476 647493 458813 459063 = true := by decide +kernel
private theorem c2_647476_p62_16 : checkR2Turbo30Range 647476 647493 459063 459313 = true := by decide +kernel
private theorem c2_647476_p62_17 : checkR2Turbo30Range 647476 647493 459313 459563 = true := by decide +kernel
private theorem c2_647476_p62_18 : checkR2Turbo30Range 647476 647493 459563 459813 = true := by decide +kernel
private theorem c2_647476_p62_19 : checkR2Turbo30Range 647476 647493 459813 460063 = true := by decide +kernel
private theorem c2_647476_p62_20 : checkR2Turbo30Range 647476 647493 460063 460313 = true := by decide +kernel
private theorem c2_647476_p62_21 : checkR2Turbo30Range 647476 647493 460313 460563 = true := by decide +kernel
private theorem c2_647476_p62_22 : checkR2Turbo30Range 647476 647493 460563 460813 = true := by decide +kernel
private theorem c2_647476_p62_23 : checkR2Turbo30Range 647476 647493 460813 461063 = true := by decide +kernel
private theorem c2_647476_p62_24 : checkR2Turbo30Range 647476 647493 461063 461313 = true := by decide +kernel
private theorem c2_647476_p62_25 : checkR2Turbo30Range 647476 647493 461313 461563 = true := by decide +kernel
private theorem c2_647476_p62_26 : checkR2Turbo30Range 647476 647493 461563 461813 = true := by decide +kernel
private theorem c2_647476_p62_27 : checkR2Turbo30Range 647476 647493 461813 462063 = true := by decide +kernel
private theorem c2_647476_p62_28 : checkR2Turbo30Range 647476 647493 462063 462313 = true := by decide +kernel
private theorem c2_647476_p62_29 : checkR2Turbo30Range 647476 647493 462313 462563 = true := by decide +kernel
private theorem c2_647476_p62_30 : checkR2Turbo30Range 647476 647493 462563 462813 = true := by decide +kernel
private theorem c2_647476_p62_31 : checkR2Turbo30Range 647476 647493 462813 463063 = true := by decide +kernel
private theorem c2_647476_p62_32 : checkR2Turbo30Range 647476 647493 463063 463313 = true := by decide +kernel
private theorem c2_647476_p62_33 : checkR2Turbo30Range 647476 647493 463313 463563 = true := by decide +kernel
private theorem c2_647476_p62_34 : checkR2Turbo30Range 647476 647493 463563 463813 = true := by decide +kernel
private theorem c2_647476_p62_35 : checkR2Turbo30Range 647476 647493 463813 464063 = true := by decide +kernel
private theorem c2_647476_p62_36 : checkR2Turbo30Range 647476 647493 464063 464313 = true := by decide +kernel
private theorem c2_647476_p62_37 : checkR2Turbo30Range 647476 647493 464313 464563 = true := by decide +kernel
private theorem c2_647476_p62_38 : checkR2Turbo30Range 647476 647493 464563 464813 = true := by decide +kernel
private theorem c2_647476_p62_39 : checkR2Turbo30Range 647476 647493 464813 464943 = true := by decide +kernel
private theorem g2_647476_p62_0 : CertTurboRange2 647476 647493 455065 463063 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_0) (CertTurboRange2.leaf c2_647476_p62_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_2) (CertTurboRange2.leaf c2_647476_p62_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_4) (CertTurboRange2.leaf c2_647476_p62_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_6) (CertTurboRange2.leaf c2_647476_p62_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_8) (CertTurboRange2.leaf c2_647476_p62_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_10) (CertTurboRange2.leaf c2_647476_p62_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_12) (CertTurboRange2.leaf c2_647476_p62_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_14) (CertTurboRange2.leaf c2_647476_p62_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_16) (CertTurboRange2.leaf c2_647476_p62_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_18) (CertTurboRange2.leaf c2_647476_p62_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_20) (CertTurboRange2.leaf c2_647476_p62_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_22) (CertTurboRange2.leaf c2_647476_p62_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_24) (CertTurboRange2.leaf c2_647476_p62_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_26) (CertTurboRange2.leaf c2_647476_p62_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_28) (CertTurboRange2.leaf c2_647476_p62_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_30) (CertTurboRange2.leaf c2_647476_p62_31))))))
private theorem g2_647476_p62_32 : CertTurboRange2 647476 647493 463063 464943 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_32) (CertTurboRange2.leaf c2_647476_p62_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_34) (CertTurboRange2.leaf c2_647476_p62_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_36) (CertTurboRange2.leaf c2_647476_p62_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p62_38) (CertTurboRange2.leaf c2_647476_p62_39))))
theorem cert_r2_647476_p62 : CertTurboRange2 647476 647493 455065 464943 :=
  (CertTurboRange2.join g2_647476_p62_0 g2_647476_p62_32)

end Collatz.RiseCapsHighR2.ChainB021
