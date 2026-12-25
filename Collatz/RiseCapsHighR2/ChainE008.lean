import Collatz.RiseCapsHighR2.ChainE007

/-!
# Zero-Mathlib Kernel Certificate `ChainE008` (R2 (384012, 384028) part 23/36: [198299, 209219])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainE008

open Collatz.RiseCapsTurboKernel

private theorem c2_384012_p23_0 : checkR2Turbo30Range 384012 384028 198299 198549 = true := by decide +kernel
private theorem c2_384012_p23_1 : checkR2Turbo30Range 384012 384028 198549 198799 = true := by decide +kernel
private theorem c2_384012_p23_2 : checkR2Turbo30Range 384012 384028 198799 199049 = true := by decide +kernel
private theorem c2_384012_p23_3 : checkR2Turbo30Range 384012 384028 199049 199299 = true := by decide +kernel
private theorem c2_384012_p23_4 : checkR2Turbo30Range 384012 384028 199299 199549 = true := by decide +kernel
private theorem c2_384012_p23_5 : checkR2Turbo30Range 384012 384028 199549 199799 = true := by decide +kernel
private theorem c2_384012_p23_6 : checkR2Turbo30Range 384012 384028 199799 200049 = true := by decide +kernel
private theorem c2_384012_p23_7 : checkR2Turbo30Range 384012 384028 200049 200299 = true := by decide +kernel
private theorem c2_384012_p23_8 : checkR2Turbo30Range 384012 384028 200299 200549 = true := by decide +kernel
private theorem c2_384012_p23_9 : checkR2Turbo30Range 384012 384028 200549 200799 = true := by decide +kernel
private theorem c2_384012_p23_10 : checkR2Turbo30Range 384012 384028 200799 201049 = true := by decide +kernel
private theorem c2_384012_p23_11 : checkR2Turbo30Range 384012 384028 201049 201299 = true := by decide +kernel
private theorem c2_384012_p23_12 : checkR2Turbo30Range 384012 384028 201299 201549 = true := by decide +kernel
private theorem c2_384012_p23_13 : checkR2Turbo30Range 384012 384028 201549 201799 = true := by decide +kernel
private theorem c2_384012_p23_14 : checkR2Turbo30Range 384012 384028 201799 202049 = true := by decide +kernel
private theorem c2_384012_p23_15 : checkR2Turbo30Range 384012 384028 202049 202299 = true := by decide +kernel
private theorem c2_384012_p23_16 : checkR2Turbo30Range 384012 384028 202299 202549 = true := by decide +kernel
private theorem c2_384012_p23_17 : checkR2Turbo30Range 384012 384028 202549 202799 = true := by decide +kernel
private theorem c2_384012_p23_18 : checkR2Turbo30Range 384012 384028 202799 203049 = true := by decide +kernel
private theorem c2_384012_p23_19 : checkR2Turbo30Range 384012 384028 203049 203299 = true := by decide +kernel
private theorem c2_384012_p23_20 : checkR2Turbo30Range 384012 384028 203299 203549 = true := by decide +kernel
private theorem c2_384012_p23_21 : checkR2Turbo30Range 384012 384028 203549 203799 = true := by decide +kernel
private theorem c2_384012_p23_22 : checkR2Turbo30Range 384012 384028 203799 204049 = true := by decide +kernel
private theorem c2_384012_p23_23 : checkR2Turbo30Range 384012 384028 204049 204299 = true := by decide +kernel
private theorem c2_384012_p23_24 : checkR2Turbo30Range 384012 384028 204299 204549 = true := by decide +kernel
private theorem c2_384012_p23_25 : checkR2Turbo30Range 384012 384028 204549 204799 = true := by decide +kernel
private theorem c2_384012_p23_26 : checkR2Turbo30Range 384012 384028 204799 205049 = true := by decide +kernel
private theorem c2_384012_p23_27 : checkR2Turbo30Range 384012 384028 205049 205299 = true := by decide +kernel
private theorem c2_384012_p23_28 : checkR2Turbo30Range 384012 384028 205299 205549 = true := by decide +kernel
private theorem c2_384012_p23_29 : checkR2Turbo30Range 384012 384028 205549 205799 = true := by decide +kernel
private theorem c2_384012_p23_30 : checkR2Turbo30Range 384012 384028 205799 206049 = true := by decide +kernel
private theorem c2_384012_p23_31 : checkR2Turbo30Range 384012 384028 206049 206299 = true := by decide +kernel
private theorem c2_384012_p23_32 : checkR2Turbo30Range 384012 384028 206299 206549 = true := by decide +kernel
private theorem c2_384012_p23_33 : checkR2Turbo30Range 384012 384028 206549 206799 = true := by decide +kernel
private theorem c2_384012_p23_34 : checkR2Turbo30Range 384012 384028 206799 207049 = true := by decide +kernel
private theorem c2_384012_p23_35 : checkR2Turbo30Range 384012 384028 207049 207299 = true := by decide +kernel
private theorem c2_384012_p23_36 : checkR2Turbo30Range 384012 384028 207299 207549 = true := by decide +kernel
private theorem c2_384012_p23_37 : checkR2Turbo30Range 384012 384028 207549 207799 = true := by decide +kernel
private theorem c2_384012_p23_38 : checkR2Turbo30Range 384012 384028 207799 208049 = true := by decide +kernel
private theorem c2_384012_p23_39 : checkR2Turbo30Range 384012 384028 208049 208299 = true := by decide +kernel
private theorem c2_384012_p23_40 : checkR2Turbo30Range 384012 384028 208299 208549 = true := by decide +kernel
private theorem c2_384012_p23_41 : checkR2Turbo30Range 384012 384028 208549 208799 = true := by decide +kernel
private theorem c2_384012_p23_42 : checkR2Turbo30Range 384012 384028 208799 209049 = true := by decide +kernel
private theorem c2_384012_p23_43 : checkR2Turbo30Range 384012 384028 209049 209219 = true := by decide +kernel
private theorem g2_384012_p23_0 : CertTurboRange2 384012 384028 198299 206299 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_0) (CertTurboRange2.leaf c2_384012_p23_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_2) (CertTurboRange2.leaf c2_384012_p23_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_4) (CertTurboRange2.leaf c2_384012_p23_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_6) (CertTurboRange2.leaf c2_384012_p23_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_8) (CertTurboRange2.leaf c2_384012_p23_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_10) (CertTurboRange2.leaf c2_384012_p23_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_12) (CertTurboRange2.leaf c2_384012_p23_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_14) (CertTurboRange2.leaf c2_384012_p23_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_16) (CertTurboRange2.leaf c2_384012_p23_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_18) (CertTurboRange2.leaf c2_384012_p23_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_20) (CertTurboRange2.leaf c2_384012_p23_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_22) (CertTurboRange2.leaf c2_384012_p23_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_24) (CertTurboRange2.leaf c2_384012_p23_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_26) (CertTurboRange2.leaf c2_384012_p23_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_28) (CertTurboRange2.leaf c2_384012_p23_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_30) (CertTurboRange2.leaf c2_384012_p23_31))))))
private theorem g2_384012_p23_32 : CertTurboRange2 384012 384028 206299 209219 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_33) (CertTurboRange2.leaf c2_384012_p23_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_36) (CertTurboRange2.leaf c2_384012_p23_37)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_39) (CertTurboRange2.leaf c2_384012_p23_40))) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_41) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p23_42) (CertTurboRange2.leaf c2_384012_p23_43)))))
theorem cert_r2_384012_p23 : CertTurboRange2 384012 384028 198299 209219 :=
  (CertTurboRange2.join g2_384012_p23_0 g2_384012_p23_32)

end Collatz.RiseCapsHighR2.ChainE008
