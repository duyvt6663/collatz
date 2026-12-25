import Collatz.RiseCapsHighR2.ChainC001

/-!
# Zero-Mathlib Kernel Certificate `ChainC002` (R2 (247533, 247549) part 9/24: [64433, 73261])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainC002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p9_0 : checkR2Turbo30Range 247533 247549 64433 64683 = true := by decide +kernel
private theorem c2_247533_p9_1 : checkR2Turbo30Range 247533 247549 64683 64933 = true := by decide +kernel
private theorem c2_247533_p9_2 : checkR2Turbo30Range 247533 247549 64933 65183 = true := by decide +kernel
private theorem c2_247533_p9_3 : checkR2Turbo30Range 247533 247549 65183 65433 = true := by decide +kernel
private theorem c2_247533_p9_4 : checkR2Turbo30Range 247533 247549 65433 65683 = true := by decide +kernel
private theorem c2_247533_p9_5 : checkR2Turbo30Range 247533 247549 65683 65933 = true := by decide +kernel
private theorem c2_247533_p9_6 : checkR2Turbo30Range 247533 247549 65933 66183 = true := by decide +kernel
private theorem c2_247533_p9_7 : checkR2Turbo30Range 247533 247549 66183 66433 = true := by decide +kernel
private theorem c2_247533_p9_8 : checkR2Turbo30Range 247533 247549 66433 66683 = true := by decide +kernel
private theorem c2_247533_p9_9 : checkR2Turbo30Range 247533 247549 66683 66933 = true := by decide +kernel
private theorem c2_247533_p9_10 : checkR2Turbo30Range 247533 247549 66933 67183 = true := by decide +kernel
private theorem c2_247533_p9_11 : checkR2Turbo30Range 247533 247549 67183 67433 = true := by decide +kernel
private theorem c2_247533_p9_12 : checkR2Turbo30Range 247533 247549 67433 67683 = true := by decide +kernel
private theorem c2_247533_p9_13 : checkR2Turbo30Range 247533 247549 67683 67933 = true := by decide +kernel
private theorem c2_247533_p9_14 : checkR2Turbo30Range 247533 247549 67933 68183 = true := by decide +kernel
private theorem c2_247533_p9_15 : checkR2Turbo30Range 247533 247549 68183 68433 = true := by decide +kernel
private theorem c2_247533_p9_16 : checkR2Turbo30Range 247533 247549 68433 68683 = true := by decide +kernel
private theorem c2_247533_p9_17 : checkR2Turbo30Range 247533 247549 68683 68933 = true := by decide +kernel
private theorem c2_247533_p9_18 : checkR2Turbo30Range 247533 247549 68933 69183 = true := by decide +kernel
private theorem c2_247533_p9_19 : checkR2Turbo30Range 247533 247549 69183 69433 = true := by decide +kernel
private theorem c2_247533_p9_20 : checkR2Turbo30Range 247533 247549 69433 69683 = true := by decide +kernel
private theorem c2_247533_p9_21 : checkR2Turbo30Range 247533 247549 69683 69933 = true := by decide +kernel
private theorem c2_247533_p9_22 : checkR2Turbo30Range 247533 247549 69933 70183 = true := by decide +kernel
private theorem c2_247533_p9_23 : checkR2Turbo30Range 247533 247549 70183 70433 = true := by decide +kernel
private theorem c2_247533_p9_24 : checkR2Turbo30Range 247533 247549 70433 70683 = true := by decide +kernel
private theorem c2_247533_p9_25 : checkR2Turbo30Range 247533 247549 70683 70933 = true := by decide +kernel
private theorem c2_247533_p9_26 : checkR2Turbo30Range 247533 247549 70933 71183 = true := by decide +kernel
private theorem c2_247533_p9_27 : checkR2Turbo30Range 247533 247549 71183 71433 = true := by decide +kernel
private theorem c2_247533_p9_28 : checkR2Turbo30Range 247533 247549 71433 71683 = true := by decide +kernel
private theorem c2_247533_p9_29 : checkR2Turbo30Range 247533 247549 71683 71933 = true := by decide +kernel
private theorem c2_247533_p9_30 : checkR2Turbo30Range 247533 247549 71933 72183 = true := by decide +kernel
private theorem c2_247533_p9_31 : checkR2Turbo30Range 247533 247549 72183 72433 = true := by decide +kernel
private theorem c2_247533_p9_32 : checkR2Turbo30Range 247533 247549 72433 72683 = true := by decide +kernel
private theorem c2_247533_p9_33 : checkR2Turbo30Range 247533 247549 72683 72933 = true := by decide +kernel
private theorem c2_247533_p9_34 : checkR2Turbo30Range 247533 247549 72933 73183 = true := by decide +kernel
private theorem c2_247533_p9_35 : checkR2Turbo30Range 247533 247549 73183 73261 = true := by decide +kernel
private theorem g2_247533_p9_0 : CertTurboRange2 247533 247549 64433 72433 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_0) (CertTurboRange2.leaf c2_247533_p9_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_2) (CertTurboRange2.leaf c2_247533_p9_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_4) (CertTurboRange2.leaf c2_247533_p9_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_6) (CertTurboRange2.leaf c2_247533_p9_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_8) (CertTurboRange2.leaf c2_247533_p9_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_10) (CertTurboRange2.leaf c2_247533_p9_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_12) (CertTurboRange2.leaf c2_247533_p9_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_14) (CertTurboRange2.leaf c2_247533_p9_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_16) (CertTurboRange2.leaf c2_247533_p9_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_18) (CertTurboRange2.leaf c2_247533_p9_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_20) (CertTurboRange2.leaf c2_247533_p9_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_22) (CertTurboRange2.leaf c2_247533_p9_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_24) (CertTurboRange2.leaf c2_247533_p9_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_26) (CertTurboRange2.leaf c2_247533_p9_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_28) (CertTurboRange2.leaf c2_247533_p9_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_30) (CertTurboRange2.leaf c2_247533_p9_31))))))
private theorem g2_247533_p9_32 : CertTurboRange2 247533 247549 72433 73261 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_32) (CertTurboRange2.leaf c2_247533_p9_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p9_34) (CertTurboRange2.leaf c2_247533_p9_35)))
theorem cert_r2_247533_p9 : CertTurboRange2 247533 247549 64433 73261 :=
  (CertTurboRange2.join g2_247533_p9_0 g2_247533_p9_32)

end Collatz.RiseCapsHighR2.ChainC002
