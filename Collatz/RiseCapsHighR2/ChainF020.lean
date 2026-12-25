import Collatz.RiseCapsHighR2.ChainF019

/-!
# Zero-Mathlib Kernel Certificate `ChainF020` (R2 (647476, 647493) part 60/78: [435703, 445320])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainF020

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p60_0 : checkR2Turbo30Range 647476 647493 435703 435929 = true := by decide +kernel
private theorem c2_647476_p60_1 : checkR2Turbo30Range 647476 647493 435929 436155 = true := by decide +kernel
private theorem c2_647476_p60_2 : checkR2Turbo30Range 647476 647493 436155 436382 = true := by decide +kernel
private theorem c2_647476_p60_3 : checkR2Turbo30Range 647476 647493 436382 436609 = true := by decide +kernel
private theorem c2_647476_p60_4 : checkR2Turbo30Range 647476 647493 436609 436836 = true := by decide +kernel
private theorem c2_647476_p60_5 : checkR2Turbo30Range 647476 647493 436836 437063 = true := by decide +kernel
private theorem c2_647476_p60_6 : checkR2Turbo30Range 647476 647493 437063 437291 = true := by decide +kernel
private theorem c2_647476_p60_7 : checkR2Turbo30Range 647476 647493 437291 437519 = true := by decide +kernel
private theorem c2_647476_p60_8 : checkR2Turbo30Range 647476 647493 437519 437747 = true := by decide +kernel
private theorem c2_647476_p60_9 : checkR2Turbo30Range 647476 647493 437747 437975 = true := by decide +kernel
private theorem c2_647476_p60_10 : checkR2Turbo30Range 647476 647493 437975 438204 = true := by decide +kernel
private theorem c2_647476_p60_11 : checkR2Turbo30Range 647476 647493 438204 438433 = true := by decide +kernel
private theorem c2_647476_p60_12 : checkR2Turbo30Range 647476 647493 438433 438662 = true := by decide +kernel
private theorem c2_647476_p60_13 : checkR2Turbo30Range 647476 647493 438662 438891 = true := by decide +kernel
private theorem c2_647476_p60_14 : checkR2Turbo30Range 647476 647493 438891 439121 = true := by decide +kernel
private theorem c2_647476_p60_15 : checkR2Turbo30Range 647476 647493 439121 439351 = true := by decide +kernel
private theorem c2_647476_p60_16 : checkR2Turbo30Range 647476 647493 439351 439581 = true := by decide +kernel
private theorem c2_647476_p60_17 : checkR2Turbo30Range 647476 647493 439581 439811 = true := by decide +kernel
private theorem c2_647476_p60_18 : checkR2Turbo30Range 647476 647493 439811 440042 = true := by decide +kernel
private theorem c2_647476_p60_19 : checkR2Turbo30Range 647476 647493 440042 440273 = true := by decide +kernel
private theorem c2_647476_p60_20 : checkR2Turbo30Range 647476 647493 440273 440504 = true := by decide +kernel
private theorem c2_647476_p60_21 : checkR2Turbo30Range 647476 647493 440504 440735 = true := by decide +kernel
private theorem c2_647476_p60_22 : checkR2Turbo30Range 647476 647493 440735 440967 = true := by decide +kernel
private theorem c2_647476_p60_23 : checkR2Turbo30Range 647476 647493 440967 441199 = true := by decide +kernel
private theorem c2_647476_p60_24 : checkR2Turbo30Range 647476 647493 441199 441431 = true := by decide +kernel
private theorem c2_647476_p60_25 : checkR2Turbo30Range 647476 647493 441431 441663 = true := by decide +kernel
private theorem c2_647476_p60_26 : checkR2Turbo30Range 647476 647493 441663 441896 = true := by decide +kernel
private theorem c2_647476_p60_27 : checkR2Turbo30Range 647476 647493 441896 442129 = true := by decide +kernel
private theorem c2_647476_p60_28 : checkR2Turbo30Range 647476 647493 442129 442362 = true := by decide +kernel
private theorem c2_647476_p60_29 : checkR2Turbo30Range 647476 647493 442362 442596 = true := by decide +kernel
private theorem c2_647476_p60_30 : checkR2Turbo30Range 647476 647493 442596 442830 = true := by decide +kernel
private theorem c2_647476_p60_31 : checkR2Turbo30Range 647476 647493 442830 443064 = true := by decide +kernel
private theorem c2_647476_p60_32 : checkR2Turbo30Range 647476 647493 443064 443298 = true := by decide +kernel
private theorem c2_647476_p60_33 : checkR2Turbo30Range 647476 647493 443298 443533 = true := by decide +kernel
private theorem c2_647476_p60_34 : checkR2Turbo30Range 647476 647493 443533 443768 = true := by decide +kernel
private theorem c2_647476_p60_35 : checkR2Turbo30Range 647476 647493 443768 444003 = true := by decide +kernel
private theorem c2_647476_p60_36 : checkR2Turbo30Range 647476 647493 444003 444238 = true := by decide +kernel
private theorem c2_647476_p60_37 : checkR2Turbo30Range 647476 647493 444238 444474 = true := by decide +kernel
private theorem c2_647476_p60_38 : checkR2Turbo30Range 647476 647493 444474 444710 = true := by decide +kernel
private theorem c2_647476_p60_39 : checkR2Turbo30Range 647476 647493 444710 444946 = true := by decide +kernel
private theorem c2_647476_p60_40 : checkR2Turbo30Range 647476 647493 444946 445183 = true := by decide +kernel
private theorem c2_647476_p60_41 : checkR2Turbo30Range 647476 647493 445183 445320 = true := by decide +kernel
private theorem g2_647476_p60_0 : CertTurboRange2 647476 647493 435703 443064 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_0) (CertTurboRange2.leaf c2_647476_p60_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_2) (CertTurboRange2.leaf c2_647476_p60_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_4) (CertTurboRange2.leaf c2_647476_p60_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_6) (CertTurboRange2.leaf c2_647476_p60_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_8) (CertTurboRange2.leaf c2_647476_p60_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_10) (CertTurboRange2.leaf c2_647476_p60_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_12) (CertTurboRange2.leaf c2_647476_p60_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_14) (CertTurboRange2.leaf c2_647476_p60_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_16) (CertTurboRange2.leaf c2_647476_p60_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_18) (CertTurboRange2.leaf c2_647476_p60_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_20) (CertTurboRange2.leaf c2_647476_p60_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_22) (CertTurboRange2.leaf c2_647476_p60_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_24) (CertTurboRange2.leaf c2_647476_p60_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_26) (CertTurboRange2.leaf c2_647476_p60_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_28) (CertTurboRange2.leaf c2_647476_p60_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_30) (CertTurboRange2.leaf c2_647476_p60_31))))))
private theorem g2_647476_p60_32 : CertTurboRange2 647476 647493 443064 445320 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_32) (CertTurboRange2.leaf c2_647476_p60_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_35) (CertTurboRange2.leaf c2_647476_p60_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_37) (CertTurboRange2.leaf c2_647476_p60_38)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_39) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p60_40) (CertTurboRange2.leaf c2_647476_p60_41)))))
theorem cert_r2_647476_p60 : CertTurboRange2 647476 647493 435703 445320 :=
  (CertTurboRange2.join g2_647476_p60_0 g2_647476_p60_32)

end Collatz.RiseCapsHighR2.ChainF020
