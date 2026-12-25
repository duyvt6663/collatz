import Collatz.RiseCapsHighR2.ChainF001

/-!
# Zero-Mathlib Kernel Certificate `ChainF002` (R2 (247533, 247549) part 12/24: [91569, 101083])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainF002

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p12_0 : checkR2Turbo30Range 247533 247549 91569 91819 = true := by decide +kernel
private theorem c2_247533_p12_1 : checkR2Turbo30Range 247533 247549 91819 92069 = true := by decide +kernel
private theorem c2_247533_p12_2 : checkR2Turbo30Range 247533 247549 92069 92319 = true := by decide +kernel
private theorem c2_247533_p12_3 : checkR2Turbo30Range 247533 247549 92319 92569 = true := by decide +kernel
private theorem c2_247533_p12_4 : checkR2Turbo30Range 247533 247549 92569 92819 = true := by decide +kernel
private theorem c2_247533_p12_5 : checkR2Turbo30Range 247533 247549 92819 93069 = true := by decide +kernel
private theorem c2_247533_p12_6 : checkR2Turbo30Range 247533 247549 93069 93319 = true := by decide +kernel
private theorem c2_247533_p12_7 : checkR2Turbo30Range 247533 247549 93319 93569 = true := by decide +kernel
private theorem c2_247533_p12_8 : checkR2Turbo30Range 247533 247549 93569 93819 = true := by decide +kernel
private theorem c2_247533_p12_9 : checkR2Turbo30Range 247533 247549 93819 94069 = true := by decide +kernel
private theorem c2_247533_p12_10 : checkR2Turbo30Range 247533 247549 94069 94319 = true := by decide +kernel
private theorem c2_247533_p12_11 : checkR2Turbo30Range 247533 247549 94319 94569 = true := by decide +kernel
private theorem c2_247533_p12_12 : checkR2Turbo30Range 247533 247549 94569 94819 = true := by decide +kernel
private theorem c2_247533_p12_13 : checkR2Turbo30Range 247533 247549 94819 95069 = true := by decide +kernel
private theorem c2_247533_p12_14 : checkR2Turbo30Range 247533 247549 95069 95319 = true := by decide +kernel
private theorem c2_247533_p12_15 : checkR2Turbo30Range 247533 247549 95319 95569 = true := by decide +kernel
private theorem c2_247533_p12_16 : checkR2Turbo30Range 247533 247549 95569 95819 = true := by decide +kernel
private theorem c2_247533_p12_17 : checkR2Turbo30Range 247533 247549 95819 96069 = true := by decide +kernel
private theorem c2_247533_p12_18 : checkR2Turbo30Range 247533 247549 96069 96319 = true := by decide +kernel
private theorem c2_247533_p12_19 : checkR2Turbo30Range 247533 247549 96319 96569 = true := by decide +kernel
private theorem c2_247533_p12_20 : checkR2Turbo30Range 247533 247549 96569 96819 = true := by decide +kernel
private theorem c2_247533_p12_21 : checkR2Turbo30Range 247533 247549 96819 97069 = true := by decide +kernel
private theorem c2_247533_p12_22 : checkR2Turbo30Range 247533 247549 97069 97319 = true := by decide +kernel
private theorem c2_247533_p12_23 : checkR2Turbo30Range 247533 247549 97319 97569 = true := by decide +kernel
private theorem c2_247533_p12_24 : checkR2Turbo30Range 247533 247549 97569 97819 = true := by decide +kernel
private theorem c2_247533_p12_25 : checkR2Turbo30Range 247533 247549 97819 98069 = true := by decide +kernel
private theorem c2_247533_p12_26 : checkR2Turbo30Range 247533 247549 98069 98319 = true := by decide +kernel
private theorem c2_247533_p12_27 : checkR2Turbo30Range 247533 247549 98319 98569 = true := by decide +kernel
private theorem c2_247533_p12_28 : checkR2Turbo30Range 247533 247549 98569 98819 = true := by decide +kernel
private theorem c2_247533_p12_29 : checkR2Turbo30Range 247533 247549 98819 99069 = true := by decide +kernel
private theorem c2_247533_p12_30 : checkR2Turbo30Range 247533 247549 99069 99319 = true := by decide +kernel
private theorem c2_247533_p12_31 : checkR2Turbo30Range 247533 247549 99319 99569 = true := by decide +kernel
private theorem c2_247533_p12_32 : checkR2Turbo30Range 247533 247549 99569 99819 = true := by decide +kernel
private theorem c2_247533_p12_33 : checkR2Turbo30Range 247533 247549 99819 100069 = true := by decide +kernel
private theorem c2_247533_p12_34 : checkR2Turbo30Range 247533 247549 100069 100319 = true := by decide +kernel
private theorem c2_247533_p12_35 : checkR2Turbo30Range 247533 247549 100319 100569 = true := by decide +kernel
private theorem c2_247533_p12_36 : checkR2Turbo30Range 247533 247549 100569 100819 = true := by decide +kernel
private theorem c2_247533_p12_37 : checkR2Turbo30Range 247533 247549 100819 101069 = true := by decide +kernel
private theorem c2_247533_p12_38 : checkR2Turbo30Range 247533 247549 101069 101083 = true := by decide +kernel
private theorem g2_247533_p12_0 : CertTurboRange2 247533 247549 91569 99569 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_0) (CertTurboRange2.leaf c2_247533_p12_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_2) (CertTurboRange2.leaf c2_247533_p12_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_4) (CertTurboRange2.leaf c2_247533_p12_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_6) (CertTurboRange2.leaf c2_247533_p12_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_8) (CertTurboRange2.leaf c2_247533_p12_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_10) (CertTurboRange2.leaf c2_247533_p12_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_12) (CertTurboRange2.leaf c2_247533_p12_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_14) (CertTurboRange2.leaf c2_247533_p12_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_16) (CertTurboRange2.leaf c2_247533_p12_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_18) (CertTurboRange2.leaf c2_247533_p12_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_20) (CertTurboRange2.leaf c2_247533_p12_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_22) (CertTurboRange2.leaf c2_247533_p12_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_24) (CertTurboRange2.leaf c2_247533_p12_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_26) (CertTurboRange2.leaf c2_247533_p12_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_28) (CertTurboRange2.leaf c2_247533_p12_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_30) (CertTurboRange2.leaf c2_247533_p12_31))))))
private theorem g2_247533_p12_32 : CertTurboRange2 247533 247549 99569 101083 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_33) (CertTurboRange2.leaf c2_247533_p12_34))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_35) (CertTurboRange2.leaf c2_247533_p12_36)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p12_37) (CertTurboRange2.leaf c2_247533_p12_38))))
theorem cert_r2_247533_p12 : CertTurboRange2 247533 247549 91569 101083 :=
  (CertTurboRange2.join g2_247533_p12_0 g2_247533_p12_32)

end Collatz.RiseCapsHighR2.ChainF002
