import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainF001` (R2 (247533, 247549) part 6/24: [39085, 47357])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainF001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p6_0 : checkR2Turbo30Range 247533 247549 39085 39315 = true := by decide +kernel
private theorem c2_247533_p6_1 : checkR2Turbo30Range 247533 247549 39315 39545 = true := by decide +kernel
private theorem c2_247533_p6_2 : checkR2Turbo30Range 247533 247549 39545 39775 = true := by decide +kernel
private theorem c2_247533_p6_3 : checkR2Turbo30Range 247533 247549 39775 40006 = true := by decide +kernel
private theorem c2_247533_p6_4 : checkR2Turbo30Range 247533 247549 40006 40237 = true := by decide +kernel
private theorem c2_247533_p6_5 : checkR2Turbo30Range 247533 247549 40237 40468 = true := by decide +kernel
private theorem c2_247533_p6_6 : checkR2Turbo30Range 247533 247549 40468 40699 = true := by decide +kernel
private theorem c2_247533_p6_7 : checkR2Turbo30Range 247533 247549 40699 40931 = true := by decide +kernel
private theorem c2_247533_p6_8 : checkR2Turbo30Range 247533 247549 40931 41163 = true := by decide +kernel
private theorem c2_247533_p6_9 : checkR2Turbo30Range 247533 247549 41163 41395 = true := by decide +kernel
private theorem c2_247533_p6_10 : checkR2Turbo30Range 247533 247549 41395 41627 = true := by decide +kernel
private theorem c2_247533_p6_11 : checkR2Turbo30Range 247533 247549 41627 41860 = true := by decide +kernel
private theorem c2_247533_p6_12 : checkR2Turbo30Range 247533 247549 41860 42093 = true := by decide +kernel
private theorem c2_247533_p6_13 : checkR2Turbo30Range 247533 247549 42093 42326 = true := by decide +kernel
private theorem c2_247533_p6_14 : checkR2Turbo30Range 247533 247549 42326 42559 = true := by decide +kernel
private theorem c2_247533_p6_15 : checkR2Turbo30Range 247533 247549 42559 42793 = true := by decide +kernel
private theorem c2_247533_p6_16 : checkR2Turbo30Range 247533 247549 42793 43027 = true := by decide +kernel
private theorem c2_247533_p6_17 : checkR2Turbo30Range 247533 247549 43027 43261 = true := by decide +kernel
private theorem c2_247533_p6_18 : checkR2Turbo30Range 247533 247549 43261 43495 = true := by decide +kernel
private theorem c2_247533_p6_19 : checkR2Turbo30Range 247533 247549 43495 43730 = true := by decide +kernel
private theorem c2_247533_p6_20 : checkR2Turbo30Range 247533 247549 43730 43965 = true := by decide +kernel
private theorem c2_247533_p6_21 : checkR2Turbo30Range 247533 247549 43965 44200 = true := by decide +kernel
private theorem c2_247533_p6_22 : checkR2Turbo30Range 247533 247549 44200 44436 = true := by decide +kernel
private theorem c2_247533_p6_23 : checkR2Turbo30Range 247533 247549 44436 44672 = true := by decide +kernel
private theorem c2_247533_p6_24 : checkR2Turbo30Range 247533 247549 44672 44908 = true := by decide +kernel
private theorem c2_247533_p6_25 : checkR2Turbo30Range 247533 247549 44908 45144 = true := by decide +kernel
private theorem c2_247533_p6_26 : checkR2Turbo30Range 247533 247549 45144 45381 = true := by decide +kernel
private theorem c2_247533_p6_27 : checkR2Turbo30Range 247533 247549 45381 45618 = true := by decide +kernel
private theorem c2_247533_p6_28 : checkR2Turbo30Range 247533 247549 45618 45855 = true := by decide +kernel
private theorem c2_247533_p6_29 : checkR2Turbo30Range 247533 247549 45855 46093 = true := by decide +kernel
private theorem c2_247533_p6_30 : checkR2Turbo30Range 247533 247549 46093 46331 = true := by decide +kernel
private theorem c2_247533_p6_31 : checkR2Turbo30Range 247533 247549 46331 46569 = true := by decide +kernel
private theorem c2_247533_p6_32 : checkR2Turbo30Range 247533 247549 46569 46807 = true := by decide +kernel
private theorem c2_247533_p6_33 : checkR2Turbo30Range 247533 247549 46807 47046 = true := by decide +kernel
private theorem c2_247533_p6_34 : checkR2Turbo30Range 247533 247549 47046 47285 = true := by decide +kernel
private theorem c2_247533_p6_35 : checkR2Turbo30Range 247533 247549 47285 47357 = true := by decide +kernel
private theorem g2_247533_p6_0 : CertTurboRange2 247533 247549 39085 46569 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_0) (CertTurboRange2.leaf c2_247533_p6_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_2) (CertTurboRange2.leaf c2_247533_p6_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_4) (CertTurboRange2.leaf c2_247533_p6_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_6) (CertTurboRange2.leaf c2_247533_p6_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_8) (CertTurboRange2.leaf c2_247533_p6_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_10) (CertTurboRange2.leaf c2_247533_p6_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_12) (CertTurboRange2.leaf c2_247533_p6_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_14) (CertTurboRange2.leaf c2_247533_p6_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_16) (CertTurboRange2.leaf c2_247533_p6_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_18) (CertTurboRange2.leaf c2_247533_p6_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_20) (CertTurboRange2.leaf c2_247533_p6_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_22) (CertTurboRange2.leaf c2_247533_p6_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_24) (CertTurboRange2.leaf c2_247533_p6_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_26) (CertTurboRange2.leaf c2_247533_p6_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_28) (CertTurboRange2.leaf c2_247533_p6_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_30) (CertTurboRange2.leaf c2_247533_p6_31))))))
private theorem g2_247533_p6_32 : CertTurboRange2 247533 247549 46569 47357 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_32) (CertTurboRange2.leaf c2_247533_p6_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p6_34) (CertTurboRange2.leaf c2_247533_p6_35)))
theorem cert_r2_247533_p6 : CertTurboRange2 247533 247549 39085 47357 :=
  (CertTurboRange2.join g2_247533_p6_0 g2_247533_p6_32)

end Collatz.RiseCapsHighR2.ChainF001
