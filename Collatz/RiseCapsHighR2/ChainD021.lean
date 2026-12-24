import Collatz.RiseCapsHighR2.ChainD020

/-!
# Zero-Mathlib Kernel Certificate `ChainD021` (R2 (647476, 647493) part 64/78: [474960, 485122])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainD021

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p64_0 : checkR2Turbo30Range 647476 647493 474960 475210 = true := by decide +kernel
private theorem c2_647476_p64_1 : checkR2Turbo30Range 647476 647493 475210 475460 = true := by decide +kernel
private theorem c2_647476_p64_2 : checkR2Turbo30Range 647476 647493 475460 475710 = true := by decide +kernel
private theorem c2_647476_p64_3 : checkR2Turbo30Range 647476 647493 475710 475960 = true := by decide +kernel
private theorem c2_647476_p64_4 : checkR2Turbo30Range 647476 647493 475960 476210 = true := by decide +kernel
private theorem c2_647476_p64_5 : checkR2Turbo30Range 647476 647493 476210 476460 = true := by decide +kernel
private theorem c2_647476_p64_6 : checkR2Turbo30Range 647476 647493 476460 476710 = true := by decide +kernel
private theorem c2_647476_p64_7 : checkR2Turbo30Range 647476 647493 476710 476960 = true := by decide +kernel
private theorem c2_647476_p64_8 : checkR2Turbo30Range 647476 647493 476960 477210 = true := by decide +kernel
private theorem c2_647476_p64_9 : checkR2Turbo30Range 647476 647493 477210 477460 = true := by decide +kernel
private theorem c2_647476_p64_10 : checkR2Turbo30Range 647476 647493 477460 477710 = true := by decide +kernel
private theorem c2_647476_p64_11 : checkR2Turbo30Range 647476 647493 477710 477960 = true := by decide +kernel
private theorem c2_647476_p64_12 : checkR2Turbo30Range 647476 647493 477960 478210 = true := by decide +kernel
private theorem c2_647476_p64_13 : checkR2Turbo30Range 647476 647493 478210 478460 = true := by decide +kernel
private theorem c2_647476_p64_14 : checkR2Turbo30Range 647476 647493 478460 478710 = true := by decide +kernel
private theorem c2_647476_p64_15 : checkR2Turbo30Range 647476 647493 478710 478960 = true := by decide +kernel
private theorem c2_647476_p64_16 : checkR2Turbo30Range 647476 647493 478960 479210 = true := by decide +kernel
private theorem c2_647476_p64_17 : checkR2Turbo30Range 647476 647493 479210 479460 = true := by decide +kernel
private theorem c2_647476_p64_18 : checkR2Turbo30Range 647476 647493 479460 479710 = true := by decide +kernel
private theorem c2_647476_p64_19 : checkR2Turbo30Range 647476 647493 479710 479960 = true := by decide +kernel
private theorem c2_647476_p64_20 : checkR2Turbo30Range 647476 647493 479960 480210 = true := by decide +kernel
private theorem c2_647476_p64_21 : checkR2Turbo30Range 647476 647493 480210 480460 = true := by decide +kernel
private theorem c2_647476_p64_22 : checkR2Turbo30Range 647476 647493 480460 480710 = true := by decide +kernel
private theorem c2_647476_p64_23 : checkR2Turbo30Range 647476 647493 480710 480960 = true := by decide +kernel
private theorem c2_647476_p64_24 : checkR2Turbo30Range 647476 647493 480960 481210 = true := by decide +kernel
private theorem c2_647476_p64_25 : checkR2Turbo30Range 647476 647493 481210 481460 = true := by decide +kernel
private theorem c2_647476_p64_26 : checkR2Turbo30Range 647476 647493 481460 481710 = true := by decide +kernel
private theorem c2_647476_p64_27 : checkR2Turbo30Range 647476 647493 481710 481960 = true := by decide +kernel
private theorem c2_647476_p64_28 : checkR2Turbo30Range 647476 647493 481960 482210 = true := by decide +kernel
private theorem c2_647476_p64_29 : checkR2Turbo30Range 647476 647493 482210 482460 = true := by decide +kernel
private theorem c2_647476_p64_30 : checkR2Turbo30Range 647476 647493 482460 482710 = true := by decide +kernel
private theorem c2_647476_p64_31 : checkR2Turbo30Range 647476 647493 482710 482960 = true := by decide +kernel
private theorem c2_647476_p64_32 : checkR2Turbo30Range 647476 647493 482960 483210 = true := by decide +kernel
private theorem c2_647476_p64_33 : checkR2Turbo30Range 647476 647493 483210 483460 = true := by decide +kernel
private theorem c2_647476_p64_34 : checkR2Turbo30Range 647476 647493 483460 483710 = true := by decide +kernel
private theorem c2_647476_p64_35 : checkR2Turbo30Range 647476 647493 483710 483960 = true := by decide +kernel
private theorem c2_647476_p64_36 : checkR2Turbo30Range 647476 647493 483960 484210 = true := by decide +kernel
private theorem c2_647476_p64_37 : checkR2Turbo30Range 647476 647493 484210 484460 = true := by decide +kernel
private theorem c2_647476_p64_38 : checkR2Turbo30Range 647476 647493 484460 484710 = true := by decide +kernel
private theorem c2_647476_p64_39 : checkR2Turbo30Range 647476 647493 484710 484960 = true := by decide +kernel
private theorem c2_647476_p64_40 : checkR2Turbo30Range 647476 647493 484960 485122 = true := by decide +kernel
private theorem g2_647476_p64_0 : CertTurboRange2 647476 647493 474960 482960 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_0) (CertTurboRange2.leaf c2_647476_p64_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_2) (CertTurboRange2.leaf c2_647476_p64_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_4) (CertTurboRange2.leaf c2_647476_p64_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_6) (CertTurboRange2.leaf c2_647476_p64_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_8) (CertTurboRange2.leaf c2_647476_p64_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_10) (CertTurboRange2.leaf c2_647476_p64_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_12) (CertTurboRange2.leaf c2_647476_p64_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_14) (CertTurboRange2.leaf c2_647476_p64_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_16) (CertTurboRange2.leaf c2_647476_p64_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_18) (CertTurboRange2.leaf c2_647476_p64_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_20) (CertTurboRange2.leaf c2_647476_p64_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_22) (CertTurboRange2.leaf c2_647476_p64_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_24) (CertTurboRange2.leaf c2_647476_p64_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_26) (CertTurboRange2.leaf c2_647476_p64_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_28) (CertTurboRange2.leaf c2_647476_p64_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_30) (CertTurboRange2.leaf c2_647476_p64_31))))))
private theorem g2_647476_p64_32 : CertTurboRange2 647476 647493 482960 485122 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_32) (CertTurboRange2.leaf c2_647476_p64_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_34) (CertTurboRange2.leaf c2_647476_p64_35))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_36) (CertTurboRange2.leaf c2_647476_p64_37)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p64_39) (CertTurboRange2.leaf c2_647476_p64_40)))))
theorem cert_r2_647476_p64 : CertTurboRange2 647476 647493 474960 485122 :=
  (CertTurboRange2.join g2_647476_p64_0 g2_647476_p64_32)

end Collatz.RiseCapsHighR2.ChainD021
