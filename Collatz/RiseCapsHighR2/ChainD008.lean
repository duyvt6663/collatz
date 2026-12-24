import Collatz.RiseCapsHighR2.ChainD007

/-!
# Zero-Mathlib Kernel Certificate `ChainD008` (R2 (384012, 384028) part 22/36: [187612, 198299])
-/

set_option Elab.async false

namespace Collatz.RiseCapsHighR2.ChainD008

open Collatz.RiseCapsTurboKernel

private theorem c2_384012_p22_0 : checkR2Turbo30Range 384012 384028 187612 187856 = true := by decide +kernel
private theorem c2_384012_p22_1 : checkR2Turbo30Range 384012 384028 187856 188100 = true := by decide +kernel
private theorem c2_384012_p22_2 : checkR2Turbo30Range 384012 384028 188100 188345 = true := by decide +kernel
private theorem c2_384012_p22_3 : checkR2Turbo30Range 384012 384028 188345 188590 = true := by decide +kernel
private theorem c2_384012_p22_4 : checkR2Turbo30Range 384012 384028 188590 188835 = true := by decide +kernel
private theorem c2_384012_p22_5 : checkR2Turbo30Range 384012 384028 188835 189080 = true := by decide +kernel
private theorem c2_384012_p22_6 : checkR2Turbo30Range 384012 384028 189080 189326 = true := by decide +kernel
private theorem c2_384012_p22_7 : checkR2Turbo30Range 384012 384028 189326 189572 = true := by decide +kernel
private theorem c2_384012_p22_8 : checkR2Turbo30Range 384012 384028 189572 189818 = true := by decide +kernel
private theorem c2_384012_p22_9 : checkR2Turbo30Range 384012 384028 189818 190065 = true := by decide +kernel
private theorem c2_384012_p22_10 : checkR2Turbo30Range 384012 384028 190065 190312 = true := by decide +kernel
private theorem c2_384012_p22_11 : checkR2Turbo30Range 384012 384028 190312 190559 = true := by decide +kernel
private theorem c2_384012_p22_12 : checkR2Turbo30Range 384012 384028 190559 190807 = true := by decide +kernel
private theorem c2_384012_p22_13 : checkR2Turbo30Range 384012 384028 190807 191055 = true := by decide +kernel
private theorem c2_384012_p22_14 : checkR2Turbo30Range 384012 384028 191055 191303 = true := by decide +kernel
private theorem c2_384012_p22_15 : checkR2Turbo30Range 384012 384028 191303 191552 = true := by decide +kernel
private theorem c2_384012_p22_16 : checkR2Turbo30Range 384012 384028 191552 191801 = true := by decide +kernel
private theorem c2_384012_p22_17 : checkR2Turbo30Range 384012 384028 191801 192050 = true := by decide +kernel
private theorem c2_384012_p22_18 : checkR2Turbo30Range 384012 384028 192050 192300 = true := by decide +kernel
private theorem c2_384012_p22_19 : checkR2Turbo30Range 384012 384028 192300 192550 = true := by decide +kernel
private theorem c2_384012_p22_20 : checkR2Turbo30Range 384012 384028 192550 192800 = true := by decide +kernel
private theorem c2_384012_p22_21 : checkR2Turbo30Range 384012 384028 192800 193050 = true := by decide +kernel
private theorem c2_384012_p22_22 : checkR2Turbo30Range 384012 384028 193050 193300 = true := by decide +kernel
private theorem c2_384012_p22_23 : checkR2Turbo30Range 384012 384028 193300 193550 = true := by decide +kernel
private theorem c2_384012_p22_24 : checkR2Turbo30Range 384012 384028 193550 193800 = true := by decide +kernel
private theorem c2_384012_p22_25 : checkR2Turbo30Range 384012 384028 193800 194050 = true := by decide +kernel
private theorem c2_384012_p22_26 : checkR2Turbo30Range 384012 384028 194050 194300 = true := by decide +kernel
private theorem c2_384012_p22_27 : checkR2Turbo30Range 384012 384028 194300 194550 = true := by decide +kernel
private theorem c2_384012_p22_28 : checkR2Turbo30Range 384012 384028 194550 194800 = true := by decide +kernel
private theorem c2_384012_p22_29 : checkR2Turbo30Range 384012 384028 194800 195050 = true := by decide +kernel
private theorem c2_384012_p22_30 : checkR2Turbo30Range 384012 384028 195050 195300 = true := by decide +kernel
private theorem c2_384012_p22_31 : checkR2Turbo30Range 384012 384028 195300 195550 = true := by decide +kernel
private theorem c2_384012_p22_32 : checkR2Turbo30Range 384012 384028 195550 195800 = true := by decide +kernel
private theorem c2_384012_p22_33 : checkR2Turbo30Range 384012 384028 195800 196050 = true := by decide +kernel
private theorem c2_384012_p22_34 : checkR2Turbo30Range 384012 384028 196050 196300 = true := by decide +kernel
private theorem c2_384012_p22_35 : checkR2Turbo30Range 384012 384028 196300 196550 = true := by decide +kernel
private theorem c2_384012_p22_36 : checkR2Turbo30Range 384012 384028 196550 196800 = true := by decide +kernel
private theorem c2_384012_p22_37 : checkR2Turbo30Range 384012 384028 196800 197050 = true := by decide +kernel
private theorem c2_384012_p22_38 : checkR2Turbo30Range 384012 384028 197050 197300 = true := by decide +kernel
private theorem c2_384012_p22_39 : checkR2Turbo30Range 384012 384028 197300 197550 = true := by decide +kernel
private theorem c2_384012_p22_40 : checkR2Turbo30Range 384012 384028 197550 197800 = true := by decide +kernel
private theorem c2_384012_p22_41 : checkR2Turbo30Range 384012 384028 197800 198050 = true := by decide +kernel
private theorem c2_384012_p22_42 : checkR2Turbo30Range 384012 384028 198050 198299 = true := by decide +kernel
private theorem g2_384012_p22_0 : CertTurboRange2 384012 384028 187612 195550 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_0) (CertTurboRange2.leaf c2_384012_p22_1)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_2) (CertTurboRange2.leaf c2_384012_p22_3))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_4) (CertTurboRange2.leaf c2_384012_p22_5)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_6) (CertTurboRange2.leaf c2_384012_p22_7)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_8) (CertTurboRange2.leaf c2_384012_p22_9)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_10) (CertTurboRange2.leaf c2_384012_p22_11))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_12) (CertTurboRange2.leaf c2_384012_p22_13)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_14) (CertTurboRange2.leaf c2_384012_p22_15))))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_16) (CertTurboRange2.leaf c2_384012_p22_17)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_18) (CertTurboRange2.leaf c2_384012_p22_19))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_20) (CertTurboRange2.leaf c2_384012_p22_21)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_22) (CertTurboRange2.leaf c2_384012_p22_23)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_24) (CertTurboRange2.leaf c2_384012_p22_25)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_26) (CertTurboRange2.leaf c2_384012_p22_27))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_28) (CertTurboRange2.leaf c2_384012_p22_29)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_30) (CertTurboRange2.leaf c2_384012_p22_31))))))
private theorem g2_384012_p22_32 : CertTurboRange2 384012 384028 195550 198299 := (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_32) (CertTurboRange2.leaf c2_384012_p22_33)) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_34) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_35) (CertTurboRange2.leaf c2_384012_p22_36)))) (CertTurboRange2.join (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_37) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_38) (CertTurboRange2.leaf c2_384012_p22_39))) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_40) (CertTurboRange2.join (CertTurboRange2.leaf c2_384012_p22_41) (CertTurboRange2.leaf c2_384012_p22_42)))))
theorem cert_r2_384012_p22 : CertTurboRange2 384012 384028 187612 198299 :=
  (CertTurboRange2.join g2_384012_p22_0 g2_384012_p22_32)

end Collatz.RiseCapsHighR2.ChainD008
