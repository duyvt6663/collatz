import Collatz.RiseCapsTurboKernel

/-!
# Zero-Mathlib Kernel Certificate `ChainD001` (R2 (247533, 247549) part 4/24: [23022, 30977])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainD001

open Collatz.RiseCapsTurboKernel

private theorem c2_247533_p4_0 : checkR2Turbo30Range 247533 247549 23022 23235 = true := by decide +kernel
private theorem c2_247533_p4_1 : checkR2Turbo30Range 247533 247549 23235 23449 = true := by decide +kernel
private theorem c2_247533_p4_2 : checkR2Turbo30Range 247533 247549 23449 23663 = true := by decide +kernel
private theorem c2_247533_p4_3 : checkR2Turbo30Range 247533 247549 23663 23877 = true := by decide +kernel
private theorem c2_247533_p4_4 : checkR2Turbo30Range 247533 247549 23877 24091 = true := by decide +kernel
private theorem c2_247533_p4_5 : checkR2Turbo30Range 247533 247549 24091 24305 = true := by decide +kernel
private theorem c2_247533_p4_6 : checkR2Turbo30Range 247533 247549 24305 24520 = true := by decide +kernel
private theorem c2_247533_p4_7 : checkR2Turbo30Range 247533 247549 24520 24735 = true := by decide +kernel
private theorem c2_247533_p4_8 : checkR2Turbo30Range 247533 247549 24735 24950 = true := by decide +kernel
private theorem c2_247533_p4_9 : checkR2Turbo30Range 247533 247549 24950 25165 = true := by decide +kernel
private theorem c2_247533_p4_10 : checkR2Turbo30Range 247533 247549 25165 25380 = true := by decide +kernel
private theorem c2_247533_p4_11 : checkR2Turbo30Range 247533 247549 25380 25596 = true := by decide +kernel
private theorem c2_247533_p4_12 : checkR2Turbo30Range 247533 247549 25596 25812 = true := by decide +kernel
private theorem c2_247533_p4_13 : checkR2Turbo30Range 247533 247549 25812 26028 = true := by decide +kernel
private theorem c2_247533_p4_14 : checkR2Turbo30Range 247533 247549 26028 26244 = true := by decide +kernel
private theorem c2_247533_p4_15 : checkR2Turbo30Range 247533 247549 26244 26460 = true := by decide +kernel
private theorem c2_247533_p4_16 : checkR2Turbo30Range 247533 247549 26460 26677 = true := by decide +kernel
private theorem c2_247533_p4_17 : checkR2Turbo30Range 247533 247549 26677 26894 = true := by decide +kernel
private theorem c2_247533_p4_18 : checkR2Turbo30Range 247533 247549 26894 27111 = true := by decide +kernel
private theorem c2_247533_p4_19 : checkR2Turbo30Range 247533 247549 27111 27328 = true := by decide +kernel
private theorem c2_247533_p4_20 : checkR2Turbo30Range 247533 247549 27328 27545 = true := by decide +kernel
private theorem c2_247533_p4_21 : checkR2Turbo30Range 247533 247549 27545 27763 = true := by decide +kernel
private theorem c2_247533_p4_22 : checkR2Turbo30Range 247533 247549 27763 27981 = true := by decide +kernel
private theorem c2_247533_p4_23 : checkR2Turbo30Range 247533 247549 27981 28199 = true := by decide +kernel
private theorem c2_247533_p4_24 : checkR2Turbo30Range 247533 247549 28199 28417 = true := by decide +kernel
private theorem c2_247533_p4_25 : checkR2Turbo30Range 247533 247549 28417 28636 = true := by decide +kernel
private theorem c2_247533_p4_26 : checkR2Turbo30Range 247533 247549 28636 28855 = true := by decide +kernel
private theorem c2_247533_p4_27 : checkR2Turbo30Range 247533 247549 28855 29074 = true := by decide +kernel
private theorem c2_247533_p4_28 : checkR2Turbo30Range 247533 247549 29074 29293 = true := by decide +kernel
private theorem c2_247533_p4_29 : checkR2Turbo30Range 247533 247549 29293 29512 = true := by decide +kernel
private theorem c2_247533_p4_30 : checkR2Turbo30Range 247533 247549 29512 29732 = true := by decide +kernel
private theorem c2_247533_p4_31 : checkR2Turbo30Range 247533 247549 29732 29952 = true := by decide +kernel
private theorem c2_247533_p4_32 : checkR2Turbo30Range 247533 247549 29952 30172 = true := by decide +kernel
private theorem c2_247533_p4_33 : checkR2Turbo30Range 247533 247549 30172 30392 = true := by decide +kernel
private theorem c2_247533_p4_34 : checkR2Turbo30Range 247533 247549 30392 30613 = true := by decide +kernel
private theorem c2_247533_p4_35 : checkR2Turbo30Range 247533 247549 30613 30834 = true := by decide +kernel
private theorem c2_247533_p4_36 : checkR2Turbo30Range 247533 247549 30834 30977 = true := by decide +kernel
private theorem g2_247533_p4_0 : CertTurboRange2 247533 247549 23022 29952 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_0) (CertTurboRange2.leaf c2_247533_p4_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_2) (CertTurboRange2.leaf c2_247533_p4_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_4) (CertTurboRange2.leaf c2_247533_p4_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_6) (CertTurboRange2.leaf c2_247533_p4_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_8) (CertTurboRange2.leaf c2_247533_p4_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_10) (CertTurboRange2.leaf c2_247533_p4_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_12) (CertTurboRange2.leaf c2_247533_p4_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_14) (CertTurboRange2.leaf c2_247533_p4_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_16) (CertTurboRange2.leaf c2_247533_p4_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_18) (CertTurboRange2.leaf c2_247533_p4_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_20) (CertTurboRange2.leaf c2_247533_p4_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_22) (CertTurboRange2.leaf c2_247533_p4_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_24) (CertTurboRange2.leaf c2_247533_p4_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_26) (CertTurboRange2.leaf c2_247533_p4_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_28) (CertTurboRange2.leaf c2_247533_p4_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_30) (CertTurboRange2.leaf c2_247533_p4_31))))))
private theorem g2_247533_p4_32 : CertTurboRange2 247533 247549 29952 30977 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_32) (CertTurboRange2.leaf c2_247533_p4_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_247533_p4_35) (CertTurboRange2.leaf c2_247533_p4_36))))
theorem cert_r2_247533_p4 : CertTurboRange2 247533 247549 23022 30977 :=
  (CertTurboRange2.join g2_247533_p4_0 g2_247533_p4_32)

end Collatz.RiseCapsHighR2.ChainD001
