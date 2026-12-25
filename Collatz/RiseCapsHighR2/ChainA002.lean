import Collatz.RiseCapsHighR2.ChainA001

/-!
# Zero-Mathlib Kernel Certificate `ChainA002` (R2 (247533, 247549) part 7/24: [47357, 55803])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainA002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p7_0 : checkR2Turbo30Range 247533 247549 47357 47596 = true := by decide +kernel
private theorem c2_247533_p7_1 : checkR2Turbo30Range 247533 247549 47596 47836 = true := by decide +kernel
private theorem c2_247533_p7_2 : checkR2Turbo30Range 247533 247549 47836 48076 = true := by decide +kernel
private theorem c2_247533_p7_3 : checkR2Turbo30Range 247533 247549 48076 48316 = true := by decide +kernel
private theorem c2_247533_p7_4 : checkR2Turbo30Range 247533 247549 48316 48556 = true := by decide +kernel
private theorem c2_247533_p7_5 : checkR2Turbo30Range 247533 247549 48556 48797 = true := by decide +kernel
private theorem c2_247533_p7_6 : checkR2Turbo30Range 247533 247549 48797 49038 = true := by decide +kernel
private theorem c2_247533_p7_7 : checkR2Turbo30Range 247533 247549 49038 49279 = true := by decide +kernel
private theorem c2_247533_p7_8 : checkR2Turbo30Range 247533 247549 49279 49521 = true := by decide +kernel
private theorem c2_247533_p7_9 : checkR2Turbo30Range 247533 247549 49521 49763 = true := by decide +kernel
private theorem c2_247533_p7_10 : checkR2Turbo30Range 247533 247549 49763 50005 = true := by decide +kernel
private theorem c2_247533_p7_11 : checkR2Turbo30Range 247533 247549 50005 50248 = true := by decide +kernel
private theorem c2_247533_p7_12 : checkR2Turbo30Range 247533 247549 50248 50491 = true := by decide +kernel
private theorem c2_247533_p7_13 : checkR2Turbo30Range 247533 247549 50491 50734 = true := by decide +kernel
private theorem c2_247533_p7_14 : checkR2Turbo30Range 247533 247549 50734 50977 = true := by decide +kernel
private theorem c2_247533_p7_15 : checkR2Turbo30Range 247533 247549 50977 51221 = true := by decide +kernel
private theorem c2_247533_p7_16 : checkR2Turbo30Range 247533 247549 51221 51465 = true := by decide +kernel
private theorem c2_247533_p7_17 : checkR2Turbo30Range 247533 247549 51465 51709 = true := by decide +kernel
private theorem c2_247533_p7_18 : checkR2Turbo30Range 247533 247549 51709 51954 = true := by decide +kernel
private theorem c2_247533_p7_19 : checkR2Turbo30Range 247533 247549 51954 52199 = true := by decide +kernel
private theorem c2_247533_p7_20 : checkR2Turbo30Range 247533 247549 52199 52444 = true := by decide +kernel
private theorem c2_247533_p7_21 : checkR2Turbo30Range 247533 247549 52444 52690 = true := by decide +kernel
private theorem c2_247533_p7_22 : checkR2Turbo30Range 247533 247549 52690 52936 = true := by decide +kernel
private theorem c2_247533_p7_23 : checkR2Turbo30Range 247533 247549 52936 53182 = true := by decide +kernel
private theorem c2_247533_p7_24 : checkR2Turbo30Range 247533 247549 53182 53428 = true := by decide +kernel
private theorem c2_247533_p7_25 : checkR2Turbo30Range 247533 247549 53428 53675 = true := by decide +kernel
private theorem c2_247533_p7_26 : checkR2Turbo30Range 247533 247549 53675 53922 = true := by decide +kernel
private theorem c2_247533_p7_27 : checkR2Turbo30Range 247533 247549 53922 54169 = true := by decide +kernel
private theorem c2_247533_p7_28 : checkR2Turbo30Range 247533 247549 54169 54417 = true := by decide +kernel
private theorem c2_247533_p7_29 : checkR2Turbo30Range 247533 247549 54417 54665 = true := by decide +kernel
private theorem c2_247533_p7_30 : checkR2Turbo30Range 247533 247549 54665 54913 = true := by decide +kernel
private theorem c2_247533_p7_31 : checkR2Turbo30Range 247533 247549 54913 55162 = true := by decide +kernel
private theorem c2_247533_p7_32 : checkR2Turbo30Range 247533 247549 55162 55411 = true := by decide +kernel
private theorem c2_247533_p7_33 : checkR2Turbo30Range 247533 247549 55411 55660 = true := by decide +kernel
private theorem c2_247533_p7_34 : checkR2Turbo30Range 247533 247549 55660 55803 = true := by decide +kernel
private theorem g2_247533_p7_0 : CertTurboRange2 247533 247549 47357 55162 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_0) (CertTurboRange2.leaf c2_247533_p7_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_2) (CertTurboRange2.leaf c2_247533_p7_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_4) (CertTurboRange2.leaf c2_247533_p7_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_6) (CertTurboRange2.leaf c2_247533_p7_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_8) (CertTurboRange2.leaf c2_247533_p7_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_10) (CertTurboRange2.leaf c2_247533_p7_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_12) (CertTurboRange2.leaf c2_247533_p7_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_14) (CertTurboRange2.leaf c2_247533_p7_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_16) (CertTurboRange2.leaf c2_247533_p7_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_18) (CertTurboRange2.leaf c2_247533_p7_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_20) (CertTurboRange2.leaf c2_247533_p7_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_22) (CertTurboRange2.leaf c2_247533_p7_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_24) (CertTurboRange2.leaf c2_247533_p7_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_26) (CertTurboRange2.leaf c2_247533_p7_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_28) (CertTurboRange2.leaf c2_247533_p7_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_30) (CertTurboRange2.leaf c2_247533_p7_31))))))
private theorem g2_247533_p7_32 : CertTurboRange2 247533 247549 55162 55803 := (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p7_33) (CertTurboRange2.leaf c2_247533_p7_34)))
theorem cert_r2_247533_p7 : CertTurboRange2 247533 247549 47357 55803 :=
  (CertTurboRange2.join g2_247533_p7_0 g2_247533_p7_32)

end Collatz.RiseCapsHighR2.ChainA002
