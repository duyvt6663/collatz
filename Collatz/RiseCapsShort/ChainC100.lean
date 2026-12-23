import Collatz.RiseCapsShort.ChainC099

/-!
# Zero-Mathlib Kernel Certificate `ChainC100` (R2 (24305,24328) part 9/12 (2026 steps))
-/

namespace Collatz.RiseCapsShort.ChainC100

open Collatz.RiseCapsKernel

private theorem c2_24305_p9_16203_16359 : checkR2Fast28Range 24305 24328 16203 16359 = true := by decide +kernel
private theorem c2_24305_p9_16359_16515 : checkR2Fast28Range 24305 24328 16359 16515 = true := by decide +kernel
private theorem c2_24305_p9_16515_16671 : checkR2Fast28Range 24305 24328 16515 16671 = true := by decide +kernel
private theorem c2_24305_p9_16671_16827 : checkR2Fast28Range 24305 24328 16671 16827 = true := by decide +kernel
private theorem c2_24305_p9_16827_16983 : checkR2Fast28Range 24305 24328 16827 16983 = true := by decide +kernel
private theorem c2_24305_p9_16983_17139 : checkR2Fast28Range 24305 24328 16983 17139 = true := by decide +kernel
private theorem c2_24305_p9_17139_17295 : checkR2Fast28Range 24305 24328 17139 17295 = true := by decide +kernel
private theorem c2_24305_p9_17295_17451 : checkR2Fast28Range 24305 24328 17295 17451 = true := by decide +kernel
private theorem c2_24305_p9_17451_17607 : checkR2Fast28Range 24305 24328 17451 17607 = true := by decide +kernel
private theorem c2_24305_p9_17607_17763 : checkR2Fast28Range 24305 24328 17607 17763 = true := by decide +kernel
private theorem c2_24305_p9_17763_17919 : checkR2Fast28Range 24305 24328 17763 17919 = true := by decide +kernel
private theorem c2_24305_p9_17919_18075 : checkR2Fast28Range 24305 24328 17919 18075 = true := by decide +kernel
private theorem c2_24305_p9_18075_18229 : checkR2Fast28Range 24305 24328 18075 18229 = true := by decide +kernel
theorem cert_r2_24305_p9 : CertRange2 24305 24328 16203 18229 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p9_16203_16359) (CertRange2.join (CertRange2.leaf c2_24305_p9_16359_16515) (CertRange2.leaf c2_24305_p9_16515_16671))) (CertRange2.join (CertRange2.leaf c2_24305_p9_16671_16827) (CertRange2.join (CertRange2.leaf c2_24305_p9_16827_16983) (CertRange2.leaf c2_24305_p9_16983_17139)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p9_17139_17295) (CertRange2.join (CertRange2.leaf c2_24305_p9_17295_17451) (CertRange2.leaf c2_24305_p9_17451_17607))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p9_17607_17763) (CertRange2.leaf c2_24305_p9_17763_17919)) (CertRange2.join (CertRange2.leaf c2_24305_p9_17919_18075) (CertRange2.leaf c2_24305_p9_18075_18229)))))

end Collatz.RiseCapsShort.ChainC100
