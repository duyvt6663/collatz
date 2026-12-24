import Collatz.RiseCapsHighR2.ChainF020

/-!
# Zero-Mathlib Kernel Certificate `ChainF021` (R2 (647476, 647493) part 66/78: [495435, 505907])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainF021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p66_0 : checkR2Turbo30Range 647476 647493 495435 495685 = true := by decide +kernel
private theorem c2_647476_p66_1 : checkR2Turbo30Range 647476 647493 495685 495935 = true := by decide +kernel
private theorem c2_647476_p66_2 : checkR2Turbo30Range 647476 647493 495935 496185 = true := by decide +kernel
private theorem c2_647476_p66_3 : checkR2Turbo30Range 647476 647493 496185 496435 = true := by decide +kernel
private theorem c2_647476_p66_4 : checkR2Turbo30Range 647476 647493 496435 496685 = true := by decide +kernel
private theorem c2_647476_p66_5 : checkR2Turbo30Range 647476 647493 496685 496935 = true := by decide +kernel
private theorem c2_647476_p66_6 : checkR2Turbo30Range 647476 647493 496935 497185 = true := by decide +kernel
private theorem c2_647476_p66_7 : checkR2Turbo30Range 647476 647493 497185 497435 = true := by decide +kernel
private theorem c2_647476_p66_8 : checkR2Turbo30Range 647476 647493 497435 497685 = true := by decide +kernel
private theorem c2_647476_p66_9 : checkR2Turbo30Range 647476 647493 497685 497935 = true := by decide +kernel
private theorem c2_647476_p66_10 : checkR2Turbo30Range 647476 647493 497935 498185 = true := by decide +kernel
private theorem c2_647476_p66_11 : checkR2Turbo30Range 647476 647493 498185 498435 = true := by decide +kernel
private theorem c2_647476_p66_12 : checkR2Turbo30Range 647476 647493 498435 498685 = true := by decide +kernel
private theorem c2_647476_p66_13 : checkR2Turbo30Range 647476 647493 498685 498935 = true := by decide +kernel
private theorem c2_647476_p66_14 : checkR2Turbo30Range 647476 647493 498935 499185 = true := by decide +kernel
private theorem c2_647476_p66_15 : checkR2Turbo30Range 647476 647493 499185 499435 = true := by decide +kernel
private theorem c2_647476_p66_16 : checkR2Turbo30Range 647476 647493 499435 499685 = true := by decide +kernel
private theorem c2_647476_p66_17 : checkR2Turbo30Range 647476 647493 499685 499935 = true := by decide +kernel
private theorem c2_647476_p66_18 : checkR2Turbo30Range 647476 647493 499935 500185 = true := by decide +kernel
private theorem c2_647476_p66_19 : checkR2Turbo30Range 647476 647493 500185 500435 = true := by decide +kernel
private theorem c2_647476_p66_20 : checkR2Turbo30Range 647476 647493 500435 500685 = true := by decide +kernel
private theorem c2_647476_p66_21 : checkR2Turbo30Range 647476 647493 500685 500935 = true := by decide +kernel
private theorem c2_647476_p66_22 : checkR2Turbo30Range 647476 647493 500935 501185 = true := by decide +kernel
private theorem c2_647476_p66_23 : checkR2Turbo30Range 647476 647493 501185 501435 = true := by decide +kernel
private theorem c2_647476_p66_24 : checkR2Turbo30Range 647476 647493 501435 501685 = true := by decide +kernel
private theorem c2_647476_p66_25 : checkR2Turbo30Range 647476 647493 501685 501935 = true := by decide +kernel
private theorem c2_647476_p66_26 : checkR2Turbo30Range 647476 647493 501935 502185 = true := by decide +kernel
private theorem c2_647476_p66_27 : checkR2Turbo30Range 647476 647493 502185 502435 = true := by decide +kernel
private theorem c2_647476_p66_28 : checkR2Turbo30Range 647476 647493 502435 502685 = true := by decide +kernel
private theorem c2_647476_p66_29 : checkR2Turbo30Range 647476 647493 502685 502935 = true := by decide +kernel
private theorem c2_647476_p66_30 : checkR2Turbo30Range 647476 647493 502935 503185 = true := by decide +kernel
private theorem c2_647476_p66_31 : checkR2Turbo30Range 647476 647493 503185 503435 = true := by decide +kernel
private theorem c2_647476_p66_32 : checkR2Turbo30Range 647476 647493 503435 503685 = true := by decide +kernel
private theorem c2_647476_p66_33 : checkR2Turbo30Range 647476 647493 503685 503935 = true := by decide +kernel
private theorem c2_647476_p66_34 : checkR2Turbo30Range 647476 647493 503935 504185 = true := by decide +kernel
private theorem c2_647476_p66_35 : checkR2Turbo30Range 647476 647493 504185 504435 = true := by decide +kernel
private theorem c2_647476_p66_36 : checkR2Turbo30Range 647476 647493 504435 504685 = true := by decide +kernel
private theorem c2_647476_p66_37 : checkR2Turbo30Range 647476 647493 504685 504935 = true := by decide +kernel
private theorem c2_647476_p66_38 : checkR2Turbo30Range 647476 647493 504935 505185 = true := by decide +kernel
private theorem c2_647476_p66_39 : checkR2Turbo30Range 647476 647493 505185 505435 = true := by decide +kernel
private theorem c2_647476_p66_40 : checkR2Turbo30Range 647476 647493 505435 505685 = true := by decide +kernel
private theorem c2_647476_p66_41 : checkR2Turbo30Range 647476 647493 505685 505907 = true := by decide +kernel
private theorem g2_647476_p66_0 : CertTurboRange2 647476 647493 495435 503435 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_0) (CertTurboRange2.leaf c2_647476_p66_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_2) (CertTurboRange2.leaf c2_647476_p66_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_4) (CertTurboRange2.leaf c2_647476_p66_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_6) (CertTurboRange2.leaf c2_647476_p66_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_8) (CertTurboRange2.leaf c2_647476_p66_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_10) (CertTurboRange2.leaf c2_647476_p66_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_12) (CertTurboRange2.leaf c2_647476_p66_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_14) (CertTurboRange2.leaf c2_647476_p66_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_16) (CertTurboRange2.leaf c2_647476_p66_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_18) (CertTurboRange2.leaf c2_647476_p66_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_20) (CertTurboRange2.leaf c2_647476_p66_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_22) (CertTurboRange2.leaf c2_647476_p66_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_24) (CertTurboRange2.leaf c2_647476_p66_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_26) (CertTurboRange2.leaf c2_647476_p66_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_28) (CertTurboRange2.leaf c2_647476_p66_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_30) (CertTurboRange2.leaf c2_647476_p66_31))))))
private theorem g2_647476_p66_32 : CertTurboRange2 647476 647493 503435 505907 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_32) (CertTurboRange2.leaf c2_647476_p66_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_35) (CertTurboRange2.leaf c2_647476_p66_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_37) (CertTurboRange2.leaf c2_647476_p66_38)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_39) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p66_40) (CertTurboRange2.leaf c2_647476_p66_41)))))
theorem cert_r2_647476_p66 : CertTurboRange2 647476 647493 495435 505907 :=
  (CertTurboRange2.join g2_647476_p66_0 g2_647476_p66_32)

end Collatz.RiseCapsHighR2.ChainF021
