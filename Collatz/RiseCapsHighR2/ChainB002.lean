import Collatz.RiseCapsHighR2.ChainB001

/-!
# Zero-Mathlib Kernel Certificate `ChainB002` (R2 (247533, 247549) part 8/24: [55803, 64433])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainB002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p8_0 : checkR2Turbo30Range 247533 247549 55803 56053 = true := by decide +kernel
private theorem c2_247533_p8_1 : checkR2Turbo30Range 247533 247549 56053 56303 = true := by decide +kernel
private theorem c2_247533_p8_2 : checkR2Turbo30Range 247533 247549 56303 56553 = true := by decide +kernel
private theorem c2_247533_p8_3 : checkR2Turbo30Range 247533 247549 56553 56803 = true := by decide +kernel
private theorem c2_247533_p8_4 : checkR2Turbo30Range 247533 247549 56803 57053 = true := by decide +kernel
private theorem c2_247533_p8_5 : checkR2Turbo30Range 247533 247549 57053 57303 = true := by decide +kernel
private theorem c2_247533_p8_6 : checkR2Turbo30Range 247533 247549 57303 57553 = true := by decide +kernel
private theorem c2_247533_p8_7 : checkR2Turbo30Range 247533 247549 57553 57803 = true := by decide +kernel
private theorem c2_247533_p8_8 : checkR2Turbo30Range 247533 247549 57803 58053 = true := by decide +kernel
private theorem c2_247533_p8_9 : checkR2Turbo30Range 247533 247549 58053 58303 = true := by decide +kernel
private theorem c2_247533_p8_10 : checkR2Turbo30Range 247533 247549 58303 58553 = true := by decide +kernel
private theorem c2_247533_p8_11 : checkR2Turbo30Range 247533 247549 58553 58803 = true := by decide +kernel
private theorem c2_247533_p8_12 : checkR2Turbo30Range 247533 247549 58803 59053 = true := by decide +kernel
private theorem c2_247533_p8_13 : checkR2Turbo30Range 247533 247549 59053 59303 = true := by decide +kernel
private theorem c2_247533_p8_14 : checkR2Turbo30Range 247533 247549 59303 59553 = true := by decide +kernel
private theorem c2_247533_p8_15 : checkR2Turbo30Range 247533 247549 59553 59803 = true := by decide +kernel
private theorem c2_247533_p8_16 : checkR2Turbo30Range 247533 247549 59803 60053 = true := by decide +kernel
private theorem c2_247533_p8_17 : checkR2Turbo30Range 247533 247549 60053 60303 = true := by decide +kernel
private theorem c2_247533_p8_18 : checkR2Turbo30Range 247533 247549 60303 60553 = true := by decide +kernel
private theorem c2_247533_p8_19 : checkR2Turbo30Range 247533 247549 60553 60803 = true := by decide +kernel
private theorem c2_247533_p8_20 : checkR2Turbo30Range 247533 247549 60803 61053 = true := by decide +kernel
private theorem c2_247533_p8_21 : checkR2Turbo30Range 247533 247549 61053 61303 = true := by decide +kernel
private theorem c2_247533_p8_22 : checkR2Turbo30Range 247533 247549 61303 61553 = true := by decide +kernel
private theorem c2_247533_p8_23 : checkR2Turbo30Range 247533 247549 61553 61803 = true := by decide +kernel
private theorem c2_247533_p8_24 : checkR2Turbo30Range 247533 247549 61803 62053 = true := by decide +kernel
private theorem c2_247533_p8_25 : checkR2Turbo30Range 247533 247549 62053 62303 = true := by decide +kernel
private theorem c2_247533_p8_26 : checkR2Turbo30Range 247533 247549 62303 62553 = true := by decide +kernel
private theorem c2_247533_p8_27 : checkR2Turbo30Range 247533 247549 62553 62803 = true := by decide +kernel
private theorem c2_247533_p8_28 : checkR2Turbo30Range 247533 247549 62803 63053 = true := by decide +kernel
private theorem c2_247533_p8_29 : checkR2Turbo30Range 247533 247549 63053 63303 = true := by decide +kernel
private theorem c2_247533_p8_30 : checkR2Turbo30Range 247533 247549 63303 63553 = true := by decide +kernel
private theorem c2_247533_p8_31 : checkR2Turbo30Range 247533 247549 63553 63803 = true := by decide +kernel
private theorem c2_247533_p8_32 : checkR2Turbo30Range 247533 247549 63803 64053 = true := by decide +kernel
private theorem c2_247533_p8_33 : checkR2Turbo30Range 247533 247549 64053 64303 = true := by decide +kernel
private theorem c2_247533_p8_34 : checkR2Turbo30Range 247533 247549 64303 64433 = true := by decide +kernel
private theorem g2_247533_p8_0 : CertTurboRange2 247533 247549 55803 63803 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_0) (CertTurboRange2.leaf c2_247533_p8_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_2) (CertTurboRange2.leaf c2_247533_p8_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_4) (CertTurboRange2.leaf c2_247533_p8_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_6) (CertTurboRange2.leaf c2_247533_p8_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_8) (CertTurboRange2.leaf c2_247533_p8_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_10) (CertTurboRange2.leaf c2_247533_p8_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_12) (CertTurboRange2.leaf c2_247533_p8_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_14) (CertTurboRange2.leaf c2_247533_p8_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_16) (CertTurboRange2.leaf c2_247533_p8_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_18) (CertTurboRange2.leaf c2_247533_p8_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_20) (CertTurboRange2.leaf c2_247533_p8_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_22) (CertTurboRange2.leaf c2_247533_p8_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_24) (CertTurboRange2.leaf c2_247533_p8_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_26) (CertTurboRange2.leaf c2_247533_p8_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_28) (CertTurboRange2.leaf c2_247533_p8_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_30) (CertTurboRange2.leaf c2_247533_p8_31))))))
private theorem g2_247533_p8_32 : CertTurboRange2 247533 247549 63803 64433 := (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p8_33) (CertTurboRange2.leaf c2_247533_p8_34)))
theorem cert_r2_247533_p8 : CertTurboRange2 247533 247549 55803 64433 :=
  (CertTurboRange2.join g2_247533_p8_0 g2_247533_p8_32)

end Collatz.RiseCapsHighR2.ChainB002
