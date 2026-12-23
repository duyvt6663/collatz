import Collatz.RiseCapsShort.ChainC101

/-!
# Zero-Mathlib Kernel Certificate `ChainC102` (R2 (24305,24328) part 8/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainC102

open Collatz.RiseCapsKernel

private theorem c2_24305_p8_14178_14334 : checkR2Fast28Range 24305 24328 14178 14334 = true := by decide +kernel
private theorem c2_24305_p8_14334_14490 : checkR2Fast28Range 24305 24328 14334 14490 = true := by decide +kernel
private theorem c2_24305_p8_14490_14646 : checkR2Fast28Range 24305 24328 14490 14646 = true := by decide +kernel
private theorem c2_24305_p8_14646_14802 : checkR2Fast28Range 24305 24328 14646 14802 = true := by decide +kernel
private theorem c2_24305_p8_14802_14958 : checkR2Fast28Range 24305 24328 14802 14958 = true := by decide +kernel
private theorem c2_24305_p8_14958_15114 : checkR2Fast28Range 24305 24328 14958 15114 = true := by decide +kernel
private theorem c2_24305_p8_15114_15270 : checkR2Fast28Range 24305 24328 15114 15270 = true := by decide +kernel
private theorem c2_24305_p8_15270_15426 : checkR2Fast28Range 24305 24328 15270 15426 = true := by decide +kernel
private theorem c2_24305_p8_15426_15582 : checkR2Fast28Range 24305 24328 15426 15582 = true := by decide +kernel
private theorem c2_24305_p8_15582_15738 : checkR2Fast28Range 24305 24328 15582 15738 = true := by decide +kernel
private theorem c2_24305_p8_15738_15894 : checkR2Fast28Range 24305 24328 15738 15894 = true := by decide +kernel
private theorem c2_24305_p8_15894_16050 : checkR2Fast28Range 24305 24328 15894 16050 = true := by decide +kernel
private theorem c2_24305_p8_16050_16203 : checkR2Fast28Range 24305 24328 16050 16203 = true := by decide +kernel
theorem cert_r2_24305_p8 : CertRange2 24305 24328 14178 16203 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_14178_14334) (CertRange2.join (CertRange2.leaf c2_24305_p8_14334_14490) (CertRange2.leaf c2_24305_p8_14490_14646))) (CertRange2.join (CertRange2.leaf c2_24305_p8_14646_14802) (CertRange2.join (CertRange2.leaf c2_24305_p8_14802_14958) (CertRange2.leaf c2_24305_p8_14958_15114)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_15114_15270) (CertRange2.join (CertRange2.leaf c2_24305_p8_15270_15426) (CertRange2.leaf c2_24305_p8_15426_15582))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_15582_15738) (CertRange2.leaf c2_24305_p8_15738_15894)) (CertRange2.join (CertRange2.leaf c2_24305_p8_15894_16050) (CertRange2.leaf c2_24305_p8_16050_16203)))))

end Collatz.RiseCapsShort.ChainC102
