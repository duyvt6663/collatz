import Collatz.RiseCapsHighR2.ChainC020

/-!
# Zero-Mathlib Kernel Certificate `ChainC021` (R2 (647476, 647493) part 63/78: [464943, 474960])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainC021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p63_0 : checkR2Turbo30Range 647476 647493 464943 465193 = true := by decide +kernel
private theorem c2_647476_p63_1 : checkR2Turbo30Range 647476 647493 465193 465443 = true := by decide +kernel
private theorem c2_647476_p63_2 : checkR2Turbo30Range 647476 647493 465443 465693 = true := by decide +kernel
private theorem c2_647476_p63_3 : checkR2Turbo30Range 647476 647493 465693 465943 = true := by decide +kernel
private theorem c2_647476_p63_4 : checkR2Turbo30Range 647476 647493 465943 466193 = true := by decide +kernel
private theorem c2_647476_p63_5 : checkR2Turbo30Range 647476 647493 466193 466443 = true := by decide +kernel
private theorem c2_647476_p63_6 : checkR2Turbo30Range 647476 647493 466443 466693 = true := by decide +kernel
private theorem c2_647476_p63_7 : checkR2Turbo30Range 647476 647493 466693 466943 = true := by decide +kernel
private theorem c2_647476_p63_8 : checkR2Turbo30Range 647476 647493 466943 467193 = true := by decide +kernel
private theorem c2_647476_p63_9 : checkR2Turbo30Range 647476 647493 467193 467443 = true := by decide +kernel
private theorem c2_647476_p63_10 : checkR2Turbo30Range 647476 647493 467443 467693 = true := by decide +kernel
private theorem c2_647476_p63_11 : checkR2Turbo30Range 647476 647493 467693 467943 = true := by decide +kernel
private theorem c2_647476_p63_12 : checkR2Turbo30Range 647476 647493 467943 468193 = true := by decide +kernel
private theorem c2_647476_p63_13 : checkR2Turbo30Range 647476 647493 468193 468443 = true := by decide +kernel
private theorem c2_647476_p63_14 : checkR2Turbo30Range 647476 647493 468443 468693 = true := by decide +kernel
private theorem c2_647476_p63_15 : checkR2Turbo30Range 647476 647493 468693 468943 = true := by decide +kernel
private theorem c2_647476_p63_16 : checkR2Turbo30Range 647476 647493 468943 469193 = true := by decide +kernel
private theorem c2_647476_p63_17 : checkR2Turbo30Range 647476 647493 469193 469443 = true := by decide +kernel
private theorem c2_647476_p63_18 : checkR2Turbo30Range 647476 647493 469443 469693 = true := by decide +kernel
private theorem c2_647476_p63_19 : checkR2Turbo30Range 647476 647493 469693 469943 = true := by decide +kernel
private theorem c2_647476_p63_20 : checkR2Turbo30Range 647476 647493 469943 470193 = true := by decide +kernel
private theorem c2_647476_p63_21 : checkR2Turbo30Range 647476 647493 470193 470443 = true := by decide +kernel
private theorem c2_647476_p63_22 : checkR2Turbo30Range 647476 647493 470443 470693 = true := by decide +kernel
private theorem c2_647476_p63_23 : checkR2Turbo30Range 647476 647493 470693 470943 = true := by decide +kernel
private theorem c2_647476_p63_24 : checkR2Turbo30Range 647476 647493 470943 471193 = true := by decide +kernel
private theorem c2_647476_p63_25 : checkR2Turbo30Range 647476 647493 471193 471443 = true := by decide +kernel
private theorem c2_647476_p63_26 : checkR2Turbo30Range 647476 647493 471443 471693 = true := by decide +kernel
private theorem c2_647476_p63_27 : checkR2Turbo30Range 647476 647493 471693 471943 = true := by decide +kernel
private theorem c2_647476_p63_28 : checkR2Turbo30Range 647476 647493 471943 472193 = true := by decide +kernel
private theorem c2_647476_p63_29 : checkR2Turbo30Range 647476 647493 472193 472443 = true := by decide +kernel
private theorem c2_647476_p63_30 : checkR2Turbo30Range 647476 647493 472443 472693 = true := by decide +kernel
private theorem c2_647476_p63_31 : checkR2Turbo30Range 647476 647493 472693 472943 = true := by decide +kernel
private theorem c2_647476_p63_32 : checkR2Turbo30Range 647476 647493 472943 473193 = true := by decide +kernel
private theorem c2_647476_p63_33 : checkR2Turbo30Range 647476 647493 473193 473443 = true := by decide +kernel
private theorem c2_647476_p63_34 : checkR2Turbo30Range 647476 647493 473443 473693 = true := by decide +kernel
private theorem c2_647476_p63_35 : checkR2Turbo30Range 647476 647493 473693 473943 = true := by decide +kernel
private theorem c2_647476_p63_36 : checkR2Turbo30Range 647476 647493 473943 474193 = true := by decide +kernel
private theorem c2_647476_p63_37 : checkR2Turbo30Range 647476 647493 474193 474443 = true := by decide +kernel
private theorem c2_647476_p63_38 : checkR2Turbo30Range 647476 647493 474443 474693 = true := by decide +kernel
private theorem c2_647476_p63_39 : checkR2Turbo30Range 647476 647493 474693 474943 = true := by decide +kernel
private theorem c2_647476_p63_40 : checkR2Turbo30Range 647476 647493 474943 474960 = true := by decide +kernel
private theorem g2_647476_p63_0 : CertTurboRange2 647476 647493 464943 472943 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_0) (CertTurboRange2.leaf c2_647476_p63_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_2) (CertTurboRange2.leaf c2_647476_p63_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_4) (CertTurboRange2.leaf c2_647476_p63_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_6) (CertTurboRange2.leaf c2_647476_p63_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_8) (CertTurboRange2.leaf c2_647476_p63_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_10) (CertTurboRange2.leaf c2_647476_p63_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_12) (CertTurboRange2.leaf c2_647476_p63_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_14) (CertTurboRange2.leaf c2_647476_p63_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_16) (CertTurboRange2.leaf c2_647476_p63_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_18) (CertTurboRange2.leaf c2_647476_p63_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_20) (CertTurboRange2.leaf c2_647476_p63_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_22) (CertTurboRange2.leaf c2_647476_p63_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_24) (CertTurboRange2.leaf c2_647476_p63_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_26) (CertTurboRange2.leaf c2_647476_p63_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_28) (CertTurboRange2.leaf c2_647476_p63_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_30) (CertTurboRange2.leaf c2_647476_p63_31))))))
private theorem g2_647476_p63_32 : CertTurboRange2 647476 647493 472943 474960 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_32) (CertTurboRange2.leaf c2_647476_p63_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_34) (CertTurboRange2.leaf c2_647476_p63_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_36) (CertTurboRange2.leaf c2_647476_p63_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p63_39) (CertTurboRange2.leaf c2_647476_p63_40)))))
theorem cert_r2_647476_p63 : CertTurboRange2 647476 647493 464943 474960 :=
  (CertTurboRange2.join g2_647476_p63_0 g2_647476_p63_32)

end Collatz.RiseCapsHighR2.ChainC021
