import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainE001` (R2 (247533, 247549) part 5/24: [30977, 39085])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainE001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p5_0 : checkR2Turbo30Range 247533 247549 30977 31198 = true := by decide +kernel
private theorem c2_247533_p5_1 : checkR2Turbo30Range 247533 247549 31198 31419 = true := by decide +kernel
private theorem c2_247533_p5_2 : checkR2Turbo30Range 247533 247549 31419 31641 = true := by decide +kernel
private theorem c2_247533_p5_3 : checkR2Turbo30Range 247533 247549 31641 31863 = true := by decide +kernel
private theorem c2_247533_p5_4 : checkR2Turbo30Range 247533 247549 31863 32085 = true := by decide +kernel
private theorem c2_247533_p5_5 : checkR2Turbo30Range 247533 247549 32085 32307 = true := by decide +kernel
private theorem c2_247533_p5_6 : checkR2Turbo30Range 247533 247549 32307 32530 = true := by decide +kernel
private theorem c2_247533_p5_7 : checkR2Turbo30Range 247533 247549 32530 32753 = true := by decide +kernel
private theorem c2_247533_p5_8 : checkR2Turbo30Range 247533 247549 32753 32976 = true := by decide +kernel
private theorem c2_247533_p5_9 : checkR2Turbo30Range 247533 247549 32976 33199 = true := by decide +kernel
private theorem c2_247533_p5_10 : checkR2Turbo30Range 247533 247549 33199 33422 = true := by decide +kernel
private theorem c2_247533_p5_11 : checkR2Turbo30Range 247533 247549 33422 33646 = true := by decide +kernel
private theorem c2_247533_p5_12 : checkR2Turbo30Range 247533 247549 33646 33870 = true := by decide +kernel
private theorem c2_247533_p5_13 : checkR2Turbo30Range 247533 247549 33870 34094 = true := by decide +kernel
private theorem c2_247533_p5_14 : checkR2Turbo30Range 247533 247549 34094 34318 = true := by decide +kernel
private theorem c2_247533_p5_15 : checkR2Turbo30Range 247533 247549 34318 34543 = true := by decide +kernel
private theorem c2_247533_p5_16 : checkR2Turbo30Range 247533 247549 34543 34768 = true := by decide +kernel
private theorem c2_247533_p5_17 : checkR2Turbo30Range 247533 247549 34768 34993 = true := by decide +kernel
private theorem c2_247533_p5_18 : checkR2Turbo30Range 247533 247549 34993 35218 = true := by decide +kernel
private theorem c2_247533_p5_19 : checkR2Turbo30Range 247533 247549 35218 35444 = true := by decide +kernel
private theorem c2_247533_p5_20 : checkR2Turbo30Range 247533 247549 35444 35670 = true := by decide +kernel
private theorem c2_247533_p5_21 : checkR2Turbo30Range 247533 247549 35670 35896 = true := by decide +kernel
private theorem c2_247533_p5_22 : checkR2Turbo30Range 247533 247549 35896 36122 = true := by decide +kernel
private theorem c2_247533_p5_23 : checkR2Turbo30Range 247533 247549 36122 36349 = true := by decide +kernel
private theorem c2_247533_p5_24 : checkR2Turbo30Range 247533 247549 36349 36576 = true := by decide +kernel
private theorem c2_247533_p5_25 : checkR2Turbo30Range 247533 247549 36576 36803 = true := by decide +kernel
private theorem c2_247533_p5_26 : checkR2Turbo30Range 247533 247549 36803 37030 = true := by decide +kernel
private theorem c2_247533_p5_27 : checkR2Turbo30Range 247533 247549 37030 37258 = true := by decide +kernel
private theorem c2_247533_p5_28 : checkR2Turbo30Range 247533 247549 37258 37486 = true := by decide +kernel
private theorem c2_247533_p5_29 : checkR2Turbo30Range 247533 247549 37486 37714 = true := by decide +kernel
private theorem c2_247533_p5_30 : checkR2Turbo30Range 247533 247549 37714 37942 = true := by decide +kernel
private theorem c2_247533_p5_31 : checkR2Turbo30Range 247533 247549 37942 38171 = true := by decide +kernel
private theorem c2_247533_p5_32 : checkR2Turbo30Range 247533 247549 38171 38400 = true := by decide +kernel
private theorem c2_247533_p5_33 : checkR2Turbo30Range 247533 247549 38400 38629 = true := by decide +kernel
private theorem c2_247533_p5_34 : checkR2Turbo30Range 247533 247549 38629 38858 = true := by decide +kernel
private theorem c2_247533_p5_35 : checkR2Turbo30Range 247533 247549 38858 39085 = true := by decide +kernel
private theorem g2_247533_p5_0 : CertTurboRange2 247533 247549 30977 38171 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_0) (CertTurboRange2.leaf c2_247533_p5_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_2) (CertTurboRange2.leaf c2_247533_p5_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_4) (CertTurboRange2.leaf c2_247533_p5_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_6) (CertTurboRange2.leaf c2_247533_p5_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_8) (CertTurboRange2.leaf c2_247533_p5_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_10) (CertTurboRange2.leaf c2_247533_p5_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_12) (CertTurboRange2.leaf c2_247533_p5_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_14) (CertTurboRange2.leaf c2_247533_p5_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_16) (CertTurboRange2.leaf c2_247533_p5_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_18) (CertTurboRange2.leaf c2_247533_p5_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_20) (CertTurboRange2.leaf c2_247533_p5_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_22) (CertTurboRange2.leaf c2_247533_p5_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_24) (CertTurboRange2.leaf c2_247533_p5_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_26) (CertTurboRange2.leaf c2_247533_p5_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_28) (CertTurboRange2.leaf c2_247533_p5_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_30) (CertTurboRange2.leaf c2_247533_p5_31))))))
private theorem g2_247533_p5_32 : CertTurboRange2 247533 247549 38171 39085 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_32) (CertTurboRange2.leaf c2_247533_p5_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p5_34) (CertTurboRange2.leaf c2_247533_p5_35)))
theorem cert_r2_247533_p5 : CertTurboRange2 247533 247549 30977 39085 :=
  (CertTurboRange2.join g2_247533_p5_0 g2_247533_p5_32)

end Collatz.RiseCapsHighR2.ChainE001
