import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainC001` (R2 (247533, 247549) part 3/24: [15213, 23022])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainC001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p3_0 : checkR2Turbo30Range 247533 247549 15213 15419 = true := by decide +kernel
private theorem c2_247533_p3_1 : checkR2Turbo30Range 247533 247549 15419 15625 = true := by decide +kernel
private theorem c2_247533_p3_2 : checkR2Turbo30Range 247533 247549 15625 15831 = true := by decide +kernel
private theorem c2_247533_p3_3 : checkR2Turbo30Range 247533 247549 15831 16038 = true := by decide +kernel
private theorem c2_247533_p3_4 : checkR2Turbo30Range 247533 247549 16038 16245 = true := by decide +kernel
private theorem c2_247533_p3_5 : checkR2Turbo30Range 247533 247549 16245 16452 = true := by decide +kernel
private theorem c2_247533_p3_6 : checkR2Turbo30Range 247533 247549 16452 16659 = true := by decide +kernel
private theorem c2_247533_p3_7 : checkR2Turbo30Range 247533 247549 16659 16866 = true := by decide +kernel
private theorem c2_247533_p3_8 : checkR2Turbo30Range 247533 247549 16866 17074 = true := by decide +kernel
private theorem c2_247533_p3_9 : checkR2Turbo30Range 247533 247549 17074 17282 = true := by decide +kernel
private theorem c2_247533_p3_10 : checkR2Turbo30Range 247533 247549 17282 17490 = true := by decide +kernel
private theorem c2_247533_p3_11 : checkR2Turbo30Range 247533 247549 17490 17698 = true := by decide +kernel
private theorem c2_247533_p3_12 : checkR2Turbo30Range 247533 247549 17698 17906 = true := by decide +kernel
private theorem c2_247533_p3_13 : checkR2Turbo30Range 247533 247549 17906 18115 = true := by decide +kernel
private theorem c2_247533_p3_14 : checkR2Turbo30Range 247533 247549 18115 18324 = true := by decide +kernel
private theorem c2_247533_p3_15 : checkR2Turbo30Range 247533 247549 18324 18533 = true := by decide +kernel
private theorem c2_247533_p3_16 : checkR2Turbo30Range 247533 247549 18533 18742 = true := by decide +kernel
private theorem c2_247533_p3_17 : checkR2Turbo30Range 247533 247549 18742 18951 = true := by decide +kernel
private theorem c2_247533_p3_18 : checkR2Turbo30Range 247533 247549 18951 19160 = true := by decide +kernel
private theorem c2_247533_p3_19 : checkR2Turbo30Range 247533 247549 19160 19370 = true := by decide +kernel
private theorem c2_247533_p3_20 : checkR2Turbo30Range 247533 247549 19370 19580 = true := by decide +kernel
private theorem c2_247533_p3_21 : checkR2Turbo30Range 247533 247549 19580 19790 = true := by decide +kernel
private theorem c2_247533_p3_22 : checkR2Turbo30Range 247533 247549 19790 20000 = true := by decide +kernel
private theorem c2_247533_p3_23 : checkR2Turbo30Range 247533 247549 20000 20210 = true := by decide +kernel
private theorem c2_247533_p3_24 : checkR2Turbo30Range 247533 247549 20210 20421 = true := by decide +kernel
private theorem c2_247533_p3_25 : checkR2Turbo30Range 247533 247549 20421 20632 = true := by decide +kernel
private theorem c2_247533_p3_26 : checkR2Turbo30Range 247533 247549 20632 20843 = true := by decide +kernel
private theorem c2_247533_p3_27 : checkR2Turbo30Range 247533 247549 20843 21054 = true := by decide +kernel
private theorem c2_247533_p3_28 : checkR2Turbo30Range 247533 247549 21054 21265 = true := by decide +kernel
private theorem c2_247533_p3_29 : checkR2Turbo30Range 247533 247549 21265 21477 = true := by decide +kernel
private theorem c2_247533_p3_30 : checkR2Turbo30Range 247533 247549 21477 21689 = true := by decide +kernel
private theorem c2_247533_p3_31 : checkR2Turbo30Range 247533 247549 21689 21901 = true := by decide +kernel
private theorem c2_247533_p3_32 : checkR2Turbo30Range 247533 247549 21901 22113 = true := by decide +kernel
private theorem c2_247533_p3_33 : checkR2Turbo30Range 247533 247549 22113 22325 = true := by decide +kernel
private theorem c2_247533_p3_34 : checkR2Turbo30Range 247533 247549 22325 22538 = true := by decide +kernel
private theorem c2_247533_p3_35 : checkR2Turbo30Range 247533 247549 22538 22751 = true := by decide +kernel
private theorem c2_247533_p3_36 : checkR2Turbo30Range 247533 247549 22751 22964 = true := by decide +kernel
private theorem c2_247533_p3_37 : checkR2Turbo30Range 247533 247549 22964 23022 = true := by decide +kernel
private theorem g2_247533_p3_0 : CertTurboRange2 247533 247549 15213 21901 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_0) (CertTurboRange2.leaf c2_247533_p3_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_2) (CertTurboRange2.leaf c2_247533_p3_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_4) (CertTurboRange2.leaf c2_247533_p3_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_6) (CertTurboRange2.leaf c2_247533_p3_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_8) (CertTurboRange2.leaf c2_247533_p3_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_10) (CertTurboRange2.leaf c2_247533_p3_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_12) (CertTurboRange2.leaf c2_247533_p3_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_14) (CertTurboRange2.leaf c2_247533_p3_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_16) (CertTurboRange2.leaf c2_247533_p3_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_18) (CertTurboRange2.leaf c2_247533_p3_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_20) (CertTurboRange2.leaf c2_247533_p3_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_22) (CertTurboRange2.leaf c2_247533_p3_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_24) (CertTurboRange2.leaf c2_247533_p3_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_26) (CertTurboRange2.leaf c2_247533_p3_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_28) (CertTurboRange2.leaf c2_247533_p3_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_30) (CertTurboRange2.leaf c2_247533_p3_31))))))
private theorem g2_247533_p3_32 : CertTurboRange2 247533 247549 21901 23022 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_33) (CertTurboRange2.leaf c2_247533_p3_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p3_36) (CertTurboRange2.leaf c2_247533_p3_37))))
theorem cert_r2_247533_p3 : CertTurboRange2 247533 247549 15213 23022 :=
  (CertTurboRange2.join g2_247533_p3_0 g2_247533_p3_32)

end Collatz.RiseCapsHighR2.ChainC001
