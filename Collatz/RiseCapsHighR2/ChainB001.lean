import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainB001` (R2 (247533, 247549) part 2/24: [7541, 15213])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainB001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p2_0 : checkR2Turbo30Range 247533 247549 7541 7741 = true := by decide +kernel
private theorem c2_247533_p2_1 : checkR2Turbo30Range 247533 247549 7741 7941 = true := by decide +kernel
private theorem c2_247533_p2_2 : checkR2Turbo30Range 247533 247549 7941 8141 = true := by decide +kernel
private theorem c2_247533_p2_3 : checkR2Turbo30Range 247533 247549 8141 8341 = true := by decide +kernel
private theorem c2_247533_p2_4 : checkR2Turbo30Range 247533 247549 8341 8541 = true := by decide +kernel
private theorem c2_247533_p2_5 : checkR2Turbo30Range 247533 247549 8541 8741 = true := by decide +kernel
private theorem c2_247533_p2_6 : checkR2Turbo30Range 247533 247549 8741 8942 = true := by decide +kernel
private theorem c2_247533_p2_7 : checkR2Turbo30Range 247533 247549 8942 9143 = true := by decide +kernel
private theorem c2_247533_p2_8 : checkR2Turbo30Range 247533 247549 9143 9344 = true := by decide +kernel
private theorem c2_247533_p2_9 : checkR2Turbo30Range 247533 247549 9344 9545 = true := by decide +kernel
private theorem c2_247533_p2_10 : checkR2Turbo30Range 247533 247549 9545 9746 = true := by decide +kernel
private theorem c2_247533_p2_11 : checkR2Turbo30Range 247533 247549 9746 9947 = true := by decide +kernel
private theorem c2_247533_p2_12 : checkR2Turbo30Range 247533 247549 9947 10149 = true := by decide +kernel
private theorem c2_247533_p2_13 : checkR2Turbo30Range 247533 247549 10149 10351 = true := by decide +kernel
private theorem c2_247533_p2_14 : checkR2Turbo30Range 247533 247549 10351 10553 = true := by decide +kernel
private theorem c2_247533_p2_15 : checkR2Turbo30Range 247533 247549 10553 10755 = true := by decide +kernel
private theorem c2_247533_p2_16 : checkR2Turbo30Range 247533 247549 10755 10957 = true := by decide +kernel
private theorem c2_247533_p2_17 : checkR2Turbo30Range 247533 247549 10957 11159 = true := by decide +kernel
private theorem c2_247533_p2_18 : checkR2Turbo30Range 247533 247549 11159 11362 = true := by decide +kernel
private theorem c2_247533_p2_19 : checkR2Turbo30Range 247533 247549 11362 11565 = true := by decide +kernel
private theorem c2_247533_p2_20 : checkR2Turbo30Range 247533 247549 11565 11768 = true := by decide +kernel
private theorem c2_247533_p2_21 : checkR2Turbo30Range 247533 247549 11768 11971 = true := by decide +kernel
private theorem c2_247533_p2_22 : checkR2Turbo30Range 247533 247549 11971 12174 = true := by decide +kernel
private theorem c2_247533_p2_23 : checkR2Turbo30Range 247533 247549 12174 12377 = true := by decide +kernel
private theorem c2_247533_p2_24 : checkR2Turbo30Range 247533 247549 12377 12581 = true := by decide +kernel
private theorem c2_247533_p2_25 : checkR2Turbo30Range 247533 247549 12581 12785 = true := by decide +kernel
private theorem c2_247533_p2_26 : checkR2Turbo30Range 247533 247549 12785 12989 = true := by decide +kernel
private theorem c2_247533_p2_27 : checkR2Turbo30Range 247533 247549 12989 13193 = true := by decide +kernel
private theorem c2_247533_p2_28 : checkR2Turbo30Range 247533 247549 13193 13397 = true := by decide +kernel
private theorem c2_247533_p2_29 : checkR2Turbo30Range 247533 247549 13397 13602 = true := by decide +kernel
private theorem c2_247533_p2_30 : checkR2Turbo30Range 247533 247549 13602 13807 = true := by decide +kernel
private theorem c2_247533_p2_31 : checkR2Turbo30Range 247533 247549 13807 14012 = true := by decide +kernel
private theorem c2_247533_p2_32 : checkR2Turbo30Range 247533 247549 14012 14217 = true := by decide +kernel
private theorem c2_247533_p2_33 : checkR2Turbo30Range 247533 247549 14217 14422 = true := by decide +kernel
private theorem c2_247533_p2_34 : checkR2Turbo30Range 247533 247549 14422 14627 = true := by decide +kernel
private theorem c2_247533_p2_35 : checkR2Turbo30Range 247533 247549 14627 14833 = true := by decide +kernel
private theorem c2_247533_p2_36 : checkR2Turbo30Range 247533 247549 14833 15039 = true := by decide +kernel
private theorem c2_247533_p2_37 : checkR2Turbo30Range 247533 247549 15039 15213 = true := by decide +kernel
private theorem g2_247533_p2_0 : CertTurboRange2 247533 247549 7541 14012 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_0) (CertTurboRange2.leaf c2_247533_p2_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_2) (CertTurboRange2.leaf c2_247533_p2_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_4) (CertTurboRange2.leaf c2_247533_p2_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_6) (CertTurboRange2.leaf c2_247533_p2_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_8) (CertTurboRange2.leaf c2_247533_p2_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_10) (CertTurboRange2.leaf c2_247533_p2_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_12) (CertTurboRange2.leaf c2_247533_p2_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_14) (CertTurboRange2.leaf c2_247533_p2_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_16) (CertTurboRange2.leaf c2_247533_p2_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_18) (CertTurboRange2.leaf c2_247533_p2_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_20) (CertTurboRange2.leaf c2_247533_p2_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_22) (CertTurboRange2.leaf c2_247533_p2_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_24) (CertTurboRange2.leaf c2_247533_p2_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_26) (CertTurboRange2.leaf c2_247533_p2_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_28) (CertTurboRange2.leaf c2_247533_p2_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_30) (CertTurboRange2.leaf c2_247533_p2_31))))))
private theorem g2_247533_p2_32 : CertTurboRange2 247533 247549 14012 15213 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_33) (CertTurboRange2.leaf c2_247533_p2_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p2_36) (CertTurboRange2.leaf c2_247533_p2_37))))
theorem cert_r2_247533_p2 : CertTurboRange2 247533 247549 7541 15213 :=
  (CertTurboRange2.join g2_247533_p2_0 g2_247533_p2_32)

end Collatz.RiseCapsHighR2.ChainB001
