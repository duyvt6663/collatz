import Collatz.RiseCapsHighR2.ChainC021

/-!
# Zero-Mathlib Kernel Certificate `ChainC022` (R2 (647476, 647493) part 69/78: [527357, 538352])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainC022

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p69_0 : checkR2Turbo30Range 647476 647493 527357 527607 = true := by decide +kernel
private theorem c2_647476_p69_1 : checkR2Turbo30Range 647476 647493 527607 527857 = true := by decide +kernel
private theorem c2_647476_p69_2 : checkR2Turbo30Range 647476 647493 527857 528107 = true := by decide +kernel
private theorem c2_647476_p69_3 : checkR2Turbo30Range 647476 647493 528107 528357 = true := by decide +kernel
private theorem c2_647476_p69_4 : checkR2Turbo30Range 647476 647493 528357 528607 = true := by decide +kernel
private theorem c2_647476_p69_5 : checkR2Turbo30Range 647476 647493 528607 528857 = true := by decide +kernel
private theorem c2_647476_p69_6 : checkR2Turbo30Range 647476 647493 528857 529107 = true := by decide +kernel
private theorem c2_647476_p69_7 : checkR2Turbo30Range 647476 647493 529107 529357 = true := by decide +kernel
private theorem c2_647476_p69_8 : checkR2Turbo30Range 647476 647493 529357 529607 = true := by decide +kernel
private theorem c2_647476_p69_9 : checkR2Turbo30Range 647476 647493 529607 529857 = true := by decide +kernel
private theorem c2_647476_p69_10 : checkR2Turbo30Range 647476 647493 529857 530107 = true := by decide +kernel
private theorem c2_647476_p69_11 : checkR2Turbo30Range 647476 647493 530107 530357 = true := by decide +kernel
private theorem c2_647476_p69_12 : checkR2Turbo30Range 647476 647493 530357 530607 = true := by decide +kernel
private theorem c2_647476_p69_13 : checkR2Turbo30Range 647476 647493 530607 530857 = true := by decide +kernel
private theorem c2_647476_p69_14 : checkR2Turbo30Range 647476 647493 530857 531107 = true := by decide +kernel
private theorem c2_647476_p69_15 : checkR2Turbo30Range 647476 647493 531107 531357 = true := by decide +kernel
private theorem c2_647476_p69_16 : checkR2Turbo30Range 647476 647493 531357 531607 = true := by decide +kernel
private theorem c2_647476_p69_17 : checkR2Turbo30Range 647476 647493 531607 531857 = true := by decide +kernel
private theorem c2_647476_p69_18 : checkR2Turbo30Range 647476 647493 531857 532107 = true := by decide +kernel
private theorem c2_647476_p69_19 : checkR2Turbo30Range 647476 647493 532107 532357 = true := by decide +kernel
private theorem c2_647476_p69_20 : checkR2Turbo30Range 647476 647493 532357 532607 = true := by decide +kernel
private theorem c2_647476_p69_21 : checkR2Turbo30Range 647476 647493 532607 532857 = true := by decide +kernel
private theorem c2_647476_p69_22 : checkR2Turbo30Range 647476 647493 532857 533107 = true := by decide +kernel
private theorem c2_647476_p69_23 : checkR2Turbo30Range 647476 647493 533107 533357 = true := by decide +kernel
private theorem c2_647476_p69_24 : checkR2Turbo30Range 647476 647493 533357 533607 = true := by decide +kernel
private theorem c2_647476_p69_25 : checkR2Turbo30Range 647476 647493 533607 533857 = true := by decide +kernel
private theorem c2_647476_p69_26 : checkR2Turbo30Range 647476 647493 533857 534107 = true := by decide +kernel
private theorem c2_647476_p69_27 : checkR2Turbo30Range 647476 647493 534107 534357 = true := by decide +kernel
private theorem c2_647476_p69_28 : checkR2Turbo30Range 647476 647493 534357 534607 = true := by decide +kernel
private theorem c2_647476_p69_29 : checkR2Turbo30Range 647476 647493 534607 534857 = true := by decide +kernel
private theorem c2_647476_p69_30 : checkR2Turbo30Range 647476 647493 534857 535107 = true := by decide +kernel
private theorem c2_647476_p69_31 : checkR2Turbo30Range 647476 647493 535107 535357 = true := by decide +kernel
private theorem c2_647476_p69_32 : checkR2Turbo30Range 647476 647493 535357 535607 = true := by decide +kernel
private theorem c2_647476_p69_33 : checkR2Turbo30Range 647476 647493 535607 535857 = true := by decide +kernel
private theorem c2_647476_p69_34 : checkR2Turbo30Range 647476 647493 535857 536107 = true := by decide +kernel
private theorem c2_647476_p69_35 : checkR2Turbo30Range 647476 647493 536107 536357 = true := by decide +kernel
private theorem c2_647476_p69_36 : checkR2Turbo30Range 647476 647493 536357 536607 = true := by decide +kernel
private theorem c2_647476_p69_37 : checkR2Turbo30Range 647476 647493 536607 536857 = true := by decide +kernel
private theorem c2_647476_p69_38 : checkR2Turbo30Range 647476 647493 536857 537107 = true := by decide +kernel
private theorem c2_647476_p69_39 : checkR2Turbo30Range 647476 647493 537107 537357 = true := by decide +kernel
private theorem c2_647476_p69_40 : checkR2Turbo30Range 647476 647493 537357 537607 = true := by decide +kernel
private theorem c2_647476_p69_41 : checkR2Turbo30Range 647476 647493 537607 537857 = true := by decide +kernel
private theorem c2_647476_p69_42 : checkR2Turbo30Range 647476 647493 537857 538107 = true := by decide +kernel
private theorem c2_647476_p69_43 : checkR2Turbo30Range 647476 647493 538107 538352 = true := by decide +kernel
private theorem g2_647476_p69_0 : CertTurboRange2 647476 647493 527357 535357 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_0) (CertTurboRange2.leaf c2_647476_p69_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_2) (CertTurboRange2.leaf c2_647476_p69_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_4) (CertTurboRange2.leaf c2_647476_p69_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_6) (CertTurboRange2.leaf c2_647476_p69_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_8) (CertTurboRange2.leaf c2_647476_p69_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_10) (CertTurboRange2.leaf c2_647476_p69_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_12) (CertTurboRange2.leaf c2_647476_p69_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_14) (CertTurboRange2.leaf c2_647476_p69_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_16) (CertTurboRange2.leaf c2_647476_p69_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_18) (CertTurboRange2.leaf c2_647476_p69_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_20) (CertTurboRange2.leaf c2_647476_p69_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_22) (CertTurboRange2.leaf c2_647476_p69_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_24) (CertTurboRange2.leaf c2_647476_p69_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_26) (CertTurboRange2.leaf c2_647476_p69_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_28) (CertTurboRange2.leaf c2_647476_p69_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_30) (CertTurboRange2.leaf c2_647476_p69_31))))))
private theorem g2_647476_p69_32 : CertTurboRange2 647476 647493 535357 538352 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_33) (CertTurboRange2.leaf c2_647476_p69_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_36) (CertTurboRange2.leaf c2_647476_p69_37)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_39) (CertTurboRange2.leaf c2_647476_p69_40))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_41) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p69_42) (CertTurboRange2.leaf c2_647476_p69_43)))))
theorem cert_r2_647476_p69 : CertTurboRange2 647476 647493 527357 538352 :=
  (CertTurboRange2.join g2_647476_p69_0 g2_647476_p69_32)

end Collatz.RiseCapsHighR2.ChainC022
