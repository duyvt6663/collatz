import Collatz.RiseCapsHighR2.ChainB021

/-!
# Zero-Mathlib Kernel Certificate `ChainB022` (R2 (647476, 647493) part 68/78: [516545, 527357])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainB022

open Collatz.RiseCapsTurboKernel

private theorem c2_647476_p68_0 : checkR2Turbo30Range 647476 647493 516545 516795 = true := by decide +kernel
private theorem c2_647476_p68_1 : checkR2Turbo30Range 647476 647493 516795 517045 = true := by decide +kernel
private theorem c2_647476_p68_2 : checkR2Turbo30Range 647476 647493 517045 517295 = true := by decide +kernel
private theorem c2_647476_p68_3 : checkR2Turbo30Range 647476 647493 517295 517545 = true := by decide +kernel
private theorem c2_647476_p68_4 : checkR2Turbo30Range 647476 647493 517545 517795 = true := by decide +kernel
private theorem c2_647476_p68_5 : checkR2Turbo30Range 647476 647493 517795 518045 = true := by decide +kernel
private theorem c2_647476_p68_6 : checkR2Turbo30Range 647476 647493 518045 518295 = true := by decide +kernel
private theorem c2_647476_p68_7 : checkR2Turbo30Range 647476 647493 518295 518545 = true := by decide +kernel
private theorem c2_647476_p68_8 : checkR2Turbo30Range 647476 647493 518545 518795 = true := by decide +kernel
private theorem c2_647476_p68_9 : checkR2Turbo30Range 647476 647493 518795 519045 = true := by decide +kernel
private theorem c2_647476_p68_10 : checkR2Turbo30Range 647476 647493 519045 519295 = true := by decide +kernel
private theorem c2_647476_p68_11 : checkR2Turbo30Range 647476 647493 519295 519545 = true := by decide +kernel
private theorem c2_647476_p68_12 : checkR2Turbo30Range 647476 647493 519545 519795 = true := by decide +kernel
private theorem c2_647476_p68_13 : checkR2Turbo30Range 647476 647493 519795 520045 = true := by decide +kernel
private theorem c2_647476_p68_14 : checkR2Turbo30Range 647476 647493 520045 520295 = true := by decide +kernel
private theorem c2_647476_p68_15 : checkR2Turbo30Range 647476 647493 520295 520545 = true := by decide +kernel
private theorem c2_647476_p68_16 : checkR2Turbo30Range 647476 647493 520545 520795 = true := by decide +kernel
private theorem c2_647476_p68_17 : checkR2Turbo30Range 647476 647493 520795 521045 = true := by decide +kernel
private theorem c2_647476_p68_18 : checkR2Turbo30Range 647476 647493 521045 521295 = true := by decide +kernel
private theorem c2_647476_p68_19 : checkR2Turbo30Range 647476 647493 521295 521545 = true := by decide +kernel
private theorem c2_647476_p68_20 : checkR2Turbo30Range 647476 647493 521545 521795 = true := by decide +kernel
private theorem c2_647476_p68_21 : checkR2Turbo30Range 647476 647493 521795 522045 = true := by decide +kernel
private theorem c2_647476_p68_22 : checkR2Turbo30Range 647476 647493 522045 522295 = true := by decide +kernel
private theorem c2_647476_p68_23 : checkR2Turbo30Range 647476 647493 522295 522545 = true := by decide +kernel
private theorem c2_647476_p68_24 : checkR2Turbo30Range 647476 647493 522545 522795 = true := by decide +kernel
private theorem c2_647476_p68_25 : checkR2Turbo30Range 647476 647493 522795 523045 = true := by decide +kernel
private theorem c2_647476_p68_26 : checkR2Turbo30Range 647476 647493 523045 523295 = true := by decide +kernel
private theorem c2_647476_p68_27 : checkR2Turbo30Range 647476 647493 523295 523545 = true := by decide +kernel
private theorem c2_647476_p68_28 : checkR2Turbo30Range 647476 647493 523545 523795 = true := by decide +kernel
private theorem c2_647476_p68_29 : checkR2Turbo30Range 647476 647493 523795 524045 = true := by decide +kernel
private theorem c2_647476_p68_30 : checkR2Turbo30Range 647476 647493 524045 524295 = true := by decide +kernel
private theorem c2_647476_p68_31 : checkR2Turbo30Range 647476 647493 524295 524545 = true := by decide +kernel
private theorem c2_647476_p68_32 : checkR2Turbo30Range 647476 647493 524545 524795 = true := by decide +kernel
private theorem c2_647476_p68_33 : checkR2Turbo30Range 647476 647493 524795 525045 = true := by decide +kernel
private theorem c2_647476_p68_34 : checkR2Turbo30Range 647476 647493 525045 525295 = true := by decide +kernel
private theorem c2_647476_p68_35 : checkR2Turbo30Range 647476 647493 525295 525545 = true := by decide +kernel
private theorem c2_647476_p68_36 : checkR2Turbo30Range 647476 647493 525545 525795 = true := by decide +kernel
private theorem c2_647476_p68_37 : checkR2Turbo30Range 647476 647493 525795 526045 = true := by decide +kernel
private theorem c2_647476_p68_38 : checkR2Turbo30Range 647476 647493 526045 526295 = true := by decide +kernel
private theorem c2_647476_p68_39 : checkR2Turbo30Range 647476 647493 526295 526545 = true := by decide +kernel
private theorem c2_647476_p68_40 : checkR2Turbo30Range 647476 647493 526545 526795 = true := by decide +kernel
private theorem c2_647476_p68_41 : checkR2Turbo30Range 647476 647493 526795 527045 = true := by decide +kernel
private theorem c2_647476_p68_42 : checkR2Turbo30Range 647476 647493 527045 527295 = true := by decide +kernel
private theorem c2_647476_p68_43 : checkR2Turbo30Range 647476 647493 527295 527357 = true := by decide +kernel
private theorem g2_647476_p68_0 : CertTurboRange2 647476 647493 516545 524545 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_0) (CertTurboRange2.leaf c2_647476_p68_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_2) (CertTurboRange2.leaf c2_647476_p68_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_4) (CertTurboRange2.leaf c2_647476_p68_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_6) (CertTurboRange2.leaf c2_647476_p68_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_8) (CertTurboRange2.leaf c2_647476_p68_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_10) (CertTurboRange2.leaf c2_647476_p68_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_12) (CertTurboRange2.leaf c2_647476_p68_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_14) (CertTurboRange2.leaf c2_647476_p68_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_16) (CertTurboRange2.leaf c2_647476_p68_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_18) (CertTurboRange2.leaf c2_647476_p68_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_20) (CertTurboRange2.leaf c2_647476_p68_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_22) (CertTurboRange2.leaf c2_647476_p68_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_24) (CertTurboRange2.leaf c2_647476_p68_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_26) (CertTurboRange2.leaf c2_647476_p68_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_28) (CertTurboRange2.leaf c2_647476_p68_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_30) (CertTurboRange2.leaf c2_647476_p68_31))))))
private theorem g2_647476_p68_32 : CertTurboRange2 647476 647493 524545 527357 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_32) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_33) (CertTurboRange2.leaf c2_647476_p68_34))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_35) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_36) (CertTurboRange2.leaf c2_647476_p68_37)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_38) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_39) (CertTurboRange2.leaf c2_647476_p68_40))) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_41) (CertTurboRange2.join (CertTurboRange2.leaf c2_647476_p68_42) (CertTurboRange2.leaf c2_647476_p68_43)))))
theorem cert_r2_647476_p68 : CertTurboRange2 647476 647493 516545 527357 :=
  (CertTurboRange2.join g2_647476_p68_0 g2_647476_p68_32)

end Collatz.RiseCapsHighR2.ChainB022
