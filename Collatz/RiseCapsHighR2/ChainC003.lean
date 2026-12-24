import Collatz.RiseCapsHighR2.ChainC002

/-!
# Zero-Mathlib Kernel Certificate `ChainC003` (R2 (247533, 247549) part 15/24: [120934, 131323])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainC003

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p15_0 : checkR2Turbo30Range 247533 247549 120934 121184 = true := by decide +kernel
private theorem c2_247533_p15_1 : checkR2Turbo30Range 247533 247549 121184 121434 = true := by decide +kernel
private theorem c2_247533_p15_2 : checkR2Turbo30Range 247533 247549 121434 121684 = true := by decide +kernel
private theorem c2_247533_p15_3 : checkR2Turbo30Range 247533 247549 121684 121934 = true := by decide +kernel
private theorem c2_247533_p15_4 : checkR2Turbo30Range 247533 247549 121934 122184 = true := by decide +kernel
private theorem c2_247533_p15_5 : checkR2Turbo30Range 247533 247549 122184 122434 = true := by decide +kernel
private theorem c2_247533_p15_6 : checkR2Turbo30Range 247533 247549 122434 122684 = true := by decide +kernel
private theorem c2_247533_p15_7 : checkR2Turbo30Range 247533 247549 122684 122934 = true := by decide +kernel
private theorem c2_247533_p15_8 : checkR2Turbo30Range 247533 247549 122934 123184 = true := by decide +kernel
private theorem c2_247533_p15_9 : checkR2Turbo30Range 247533 247549 123184 123434 = true := by decide +kernel
private theorem c2_247533_p15_10 : checkR2Turbo30Range 247533 247549 123434 123684 = true := by decide +kernel
private theorem c2_247533_p15_11 : checkR2Turbo30Range 247533 247549 123684 123934 = true := by decide +kernel
private theorem c2_247533_p15_12 : checkR2Turbo30Range 247533 247549 123934 124184 = true := by decide +kernel
private theorem c2_247533_p15_13 : checkR2Turbo30Range 247533 247549 124184 124434 = true := by decide +kernel
private theorem c2_247533_p15_14 : checkR2Turbo30Range 247533 247549 124434 124684 = true := by decide +kernel
private theorem c2_247533_p15_15 : checkR2Turbo30Range 247533 247549 124684 124934 = true := by decide +kernel
private theorem c2_247533_p15_16 : checkR2Turbo30Range 247533 247549 124934 125184 = true := by decide +kernel
private theorem c2_247533_p15_17 : checkR2Turbo30Range 247533 247549 125184 125434 = true := by decide +kernel
private theorem c2_247533_p15_18 : checkR2Turbo30Range 247533 247549 125434 125684 = true := by decide +kernel
private theorem c2_247533_p15_19 : checkR2Turbo30Range 247533 247549 125684 125934 = true := by decide +kernel
private theorem c2_247533_p15_20 : checkR2Turbo30Range 247533 247549 125934 126184 = true := by decide +kernel
private theorem c2_247533_p15_21 : checkR2Turbo30Range 247533 247549 126184 126434 = true := by decide +kernel
private theorem c2_247533_p15_22 : checkR2Turbo30Range 247533 247549 126434 126684 = true := by decide +kernel
private theorem c2_247533_p15_23 : checkR2Turbo30Range 247533 247549 126684 126934 = true := by decide +kernel
private theorem c2_247533_p15_24 : checkR2Turbo30Range 247533 247549 126934 127184 = true := by decide +kernel
private theorem c2_247533_p15_25 : checkR2Turbo30Range 247533 247549 127184 127434 = true := by decide +kernel
private theorem c2_247533_p15_26 : checkR2Turbo30Range 247533 247549 127434 127684 = true := by decide +kernel
private theorem c2_247533_p15_27 : checkR2Turbo30Range 247533 247549 127684 127934 = true := by decide +kernel
private theorem c2_247533_p15_28 : checkR2Turbo30Range 247533 247549 127934 128184 = true := by decide +kernel
private theorem c2_247533_p15_29 : checkR2Turbo30Range 247533 247549 128184 128434 = true := by decide +kernel
private theorem c2_247533_p15_30 : checkR2Turbo30Range 247533 247549 128434 128684 = true := by decide +kernel
private theorem c2_247533_p15_31 : checkR2Turbo30Range 247533 247549 128684 128934 = true := by decide +kernel
private theorem c2_247533_p15_32 : checkR2Turbo30Range 247533 247549 128934 129184 = true := by decide +kernel
private theorem c2_247533_p15_33 : checkR2Turbo30Range 247533 247549 129184 129434 = true := by decide +kernel
private theorem c2_247533_p15_34 : checkR2Turbo30Range 247533 247549 129434 129684 = true := by decide +kernel
private theorem c2_247533_p15_35 : checkR2Turbo30Range 247533 247549 129684 129934 = true := by decide +kernel
private theorem c2_247533_p15_36 : checkR2Turbo30Range 247533 247549 129934 130184 = true := by decide +kernel
private theorem c2_247533_p15_37 : checkR2Turbo30Range 247533 247549 130184 130434 = true := by decide +kernel
private theorem c2_247533_p15_38 : checkR2Turbo30Range 247533 247549 130434 130684 = true := by decide +kernel
private theorem c2_247533_p15_39 : checkR2Turbo30Range 247533 247549 130684 130934 = true := by decide +kernel
private theorem c2_247533_p15_40 : checkR2Turbo30Range 247533 247549 130934 131184 = true := by decide +kernel
private theorem c2_247533_p15_41 : checkR2Turbo30Range 247533 247549 131184 131323 = true := by decide +kernel
private theorem g2_247533_p15_0 : CertTurboRange2 247533 247549 120934 128934 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_0) (CertTurboRange2.leaf c2_247533_p15_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_2) (CertTurboRange2.leaf c2_247533_p15_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_4) (CertTurboRange2.leaf c2_247533_p15_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_6) (CertTurboRange2.leaf c2_247533_p15_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_8) (CertTurboRange2.leaf c2_247533_p15_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_10) (CertTurboRange2.leaf c2_247533_p15_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_12) (CertTurboRange2.leaf c2_247533_p15_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_14) (CertTurboRange2.leaf c2_247533_p15_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_16) (CertTurboRange2.leaf c2_247533_p15_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_18) (CertTurboRange2.leaf c2_247533_p15_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_20) (CertTurboRange2.leaf c2_247533_p15_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_22) (CertTurboRange2.leaf c2_247533_p15_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_24) (CertTurboRange2.leaf c2_247533_p15_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_26) (CertTurboRange2.leaf c2_247533_p15_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_28) (CertTurboRange2.leaf c2_247533_p15_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_30) (CertTurboRange2.leaf c2_247533_p15_31))))))
private theorem g2_247533_p15_32 : CertTurboRange2 247533 247549 128934 131323 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_32) (CertTurboRange2.leaf c2_247533_p15_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_35) (CertTurboRange2.leaf c2_247533_p15_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_37) (CertTurboRange2.leaf c2_247533_p15_38)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_39) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p15_40) (CertTurboRange2.leaf c2_247533_p15_41)))))
theorem cert_r2_247533_p15 : CertTurboRange2 247533 247549 120934 131323 :=
  (CertTurboRange2.join g2_247533_p15_0 g2_247533_p15_32)

end Collatz.RiseCapsHighR2.ChainC003
