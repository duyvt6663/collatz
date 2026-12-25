import Collatz.RiseCapsHighR2.ChainA021

/-!
# Zero-Mathlib Kernel Certificate `ChainA022` (R2 (647476, 647493) part 67/78: [505907, 516545])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainA022

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p67_0 : checkR2Turbo30Range 647476 647493 505907 506157 = true := by decide +kernel
private theorem c2_647476_p67_1 : checkR2Turbo30Range 647476 647493 506157 506407 = true := by decide +kernel
private theorem c2_647476_p67_2 : checkR2Turbo30Range 647476 647493 506407 506657 = true := by decide +kernel
private theorem c2_647476_p67_3 : checkR2Turbo30Range 647476 647493 506657 506907 = true := by decide +kernel
private theorem c2_647476_p67_4 : checkR2Turbo30Range 647476 647493 506907 507157 = true := by decide +kernel
private theorem c2_647476_p67_5 : checkR2Turbo30Range 647476 647493 507157 507407 = true := by decide +kernel
private theorem c2_647476_p67_6 : checkR2Turbo30Range 647476 647493 507407 507657 = true := by decide +kernel
private theorem c2_647476_p67_7 : checkR2Turbo30Range 647476 647493 507657 507907 = true := by decide +kernel
private theorem c2_647476_p67_8 : checkR2Turbo30Range 647476 647493 507907 508157 = true := by decide +kernel
private theorem c2_647476_p67_9 : checkR2Turbo30Range 647476 647493 508157 508407 = true := by decide +kernel
private theorem c2_647476_p67_10 : checkR2Turbo30Range 647476 647493 508407 508657 = true := by decide +kernel
private theorem c2_647476_p67_11 : checkR2Turbo30Range 647476 647493 508657 508907 = true := by decide +kernel
private theorem c2_647476_p67_12 : checkR2Turbo30Range 647476 647493 508907 509157 = true := by decide +kernel
private theorem c2_647476_p67_13 : checkR2Turbo30Range 647476 647493 509157 509407 = true := by decide +kernel
private theorem c2_647476_p67_14 : checkR2Turbo30Range 647476 647493 509407 509657 = true := by decide +kernel
private theorem c2_647476_p67_15 : checkR2Turbo30Range 647476 647493 509657 509907 = true := by decide +kernel
private theorem c2_647476_p67_16 : checkR2Turbo30Range 647476 647493 509907 510157 = true := by decide +kernel
private theorem c2_647476_p67_17 : checkR2Turbo30Range 647476 647493 510157 510407 = true := by decide +kernel
private theorem c2_647476_p67_18 : checkR2Turbo30Range 647476 647493 510407 510657 = true := by decide +kernel
private theorem c2_647476_p67_19 : checkR2Turbo30Range 647476 647493 510657 510907 = true := by decide +kernel
private theorem c2_647476_p67_20 : checkR2Turbo30Range 647476 647493 510907 511157 = true := by decide +kernel
private theorem c2_647476_p67_21 : checkR2Turbo30Range 647476 647493 511157 511407 = true := by decide +kernel
private theorem c2_647476_p67_22 : checkR2Turbo30Range 647476 647493 511407 511657 = true := by decide +kernel
private theorem c2_647476_p67_23 : checkR2Turbo30Range 647476 647493 511657 511907 = true := by decide +kernel
private theorem c2_647476_p67_24 : checkR2Turbo30Range 647476 647493 511907 512157 = true := by decide +kernel
private theorem c2_647476_p67_25 : checkR2Turbo30Range 647476 647493 512157 512407 = true := by decide +kernel
private theorem c2_647476_p67_26 : checkR2Turbo30Range 647476 647493 512407 512657 = true := by decide +kernel
private theorem c2_647476_p67_27 : checkR2Turbo30Range 647476 647493 512657 512907 = true := by decide +kernel
private theorem c2_647476_p67_28 : checkR2Turbo30Range 647476 647493 512907 513157 = true := by decide +kernel
private theorem c2_647476_p67_29 : checkR2Turbo30Range 647476 647493 513157 513407 = true := by decide +kernel
private theorem c2_647476_p67_30 : checkR2Turbo30Range 647476 647493 513407 513657 = true := by decide +kernel
private theorem c2_647476_p67_31 : checkR2Turbo30Range 647476 647493 513657 513907 = true := by decide +kernel
private theorem c2_647476_p67_32 : checkR2Turbo30Range 647476 647493 513907 514157 = true := by decide +kernel
private theorem c2_647476_p67_33 : checkR2Turbo30Range 647476 647493 514157 514407 = true := by decide +kernel
private theorem c2_647476_p67_34 : checkR2Turbo30Range 647476 647493 514407 514657 = true := by decide +kernel
private theorem c2_647476_p67_35 : checkR2Turbo30Range 647476 647493 514657 514907 = true := by decide +kernel
private theorem c2_647476_p67_36 : checkR2Turbo30Range 647476 647493 514907 515157 = true := by decide +kernel
private theorem c2_647476_p67_37 : checkR2Turbo30Range 647476 647493 515157 515407 = true := by decide +kernel
private theorem c2_647476_p67_38 : checkR2Turbo30Range 647476 647493 515407 515657 = true := by decide +kernel
private theorem c2_647476_p67_39 : checkR2Turbo30Range 647476 647493 515657 515907 = true := by decide +kernel
private theorem c2_647476_p67_40 : checkR2Turbo30Range 647476 647493 515907 516157 = true := by decide +kernel
private theorem c2_647476_p67_41 : checkR2Turbo30Range 647476 647493 516157 516407 = true := by decide +kernel
private theorem c2_647476_p67_42 : checkR2Turbo30Range 647476 647493 516407 516545 = true := by decide +kernel
private theorem g2_647476_p67_0 : CertTurboRange2 647476 647493 505907 513907 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_0) (CertTurboRange2.leaf c2_647476_p67_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_2) (CertTurboRange2.leaf c2_647476_p67_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_4) (CertTurboRange2.leaf c2_647476_p67_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_6) (CertTurboRange2.leaf c2_647476_p67_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_8) (CertTurboRange2.leaf c2_647476_p67_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_10) (CertTurboRange2.leaf c2_647476_p67_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_12) (CertTurboRange2.leaf c2_647476_p67_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_14) (CertTurboRange2.leaf c2_647476_p67_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_16) (CertTurboRange2.leaf c2_647476_p67_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_18) (CertTurboRange2.leaf c2_647476_p67_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_20) (CertTurboRange2.leaf c2_647476_p67_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_22) (CertTurboRange2.leaf c2_647476_p67_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_24) (CertTurboRange2.leaf c2_647476_p67_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_26) (CertTurboRange2.leaf c2_647476_p67_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_28) (CertTurboRange2.leaf c2_647476_p67_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_30) (CertTurboRange2.leaf c2_647476_p67_31))))))
private theorem g2_647476_p67_32 : CertTurboRange2 647476 647493 513907 516545 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_32) (CertTurboRange2.leaf c2_647476_p67_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_35) (CertTurboRange2.leaf c2_647476_p67_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_37) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_38) (CertTurboRange2.leaf c2_647476_p67_39))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_40) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p67_41) (CertTurboRange2.leaf c2_647476_p67_42)))))
theorem cert_r2_647476_p67 : CertTurboRange2 647476 647493 505907 516545 :=
  (CertTurboRange2.join g2_647476_p67_0 g2_647476_p67_32)

end Collatz.RiseCapsHighR2.ChainA022
