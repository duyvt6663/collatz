import Collatz.RiseCapsShort.ChainA102

/-!
# Zero-Mathlib Kernel Certificate `ChainA103` (R2 (24305,24328) part 10/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainA103

open Collatz.RiseCapsKernel

private theorem c2_24305_p10_18229_18385 : checkR2Fast28Range 24305 24328 18229 18385 = true := by decide +kernel
private theorem c2_24305_p10_18385_18541 : checkR2Fast28Range 24305 24328 18385 18541 = true := by decide +kernel
private theorem c2_24305_p10_18541_18697 : checkR2Fast28Range 24305 24328 18541 18697 = true := by decide +kernel
private theorem c2_24305_p10_18697_18853 : checkR2Fast28Range 24305 24328 18697 18853 = true := by decide +kernel
private theorem c2_24305_p10_18853_19009 : checkR2Fast28Range 24305 24328 18853 19009 = true := by decide +kernel
private theorem c2_24305_p10_19009_19165 : checkR2Fast28Range 24305 24328 19009 19165 = true := by decide +kernel
private theorem c2_24305_p10_19165_19321 : checkR2Fast28Range 24305 24328 19165 19321 = true := by decide +kernel
private theorem c2_24305_p10_19321_19477 : checkR2Fast28Range 24305 24328 19321 19477 = true := by decide +kernel
private theorem c2_24305_p10_19477_19633 : checkR2Fast28Range 24305 24328 19477 19633 = true := by decide +kernel
private theorem c2_24305_p10_19633_19789 : checkR2Fast28Range 24305 24328 19633 19789 = true := by decide +kernel
private theorem c2_24305_p10_19789_19945 : checkR2Fast28Range 24305 24328 19789 19945 = true := by decide +kernel
private theorem c2_24305_p10_19945_20101 : checkR2Fast28Range 24305 24328 19945 20101 = true := by decide +kernel
private theorem c2_24305_p10_20101_20254 : checkR2Fast28Range 24305 24328 20101 20254 = true := by decide +kernel
theorem cert_r2_24305_p10 : CertRange2 24305 24328 18229 20254 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p10_18229_18385) (CertRange2.join (CertRange2.leaf c2_24305_p10_18385_18541) (CertRange2.leaf c2_24305_p10_18541_18697))) (CertRange2.join (CertRange2.leaf c2_24305_p10_18697_18853) (CertRange2.join (CertRange2.leaf c2_24305_p10_18853_19009) (CertRange2.leaf c2_24305_p10_19009_19165)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p10_19165_19321) (CertRange2.join (CertRange2.leaf c2_24305_p10_19321_19477) (CertRange2.leaf c2_24305_p10_19477_19633))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p10_19633_19789) (CertRange2.leaf c2_24305_p10_19789_19945)) (CertRange2.join (CertRange2.leaf c2_24305_p10_19945_20101) (CertRange2.leaf c2_24305_p10_20101_20254)))))

end Collatz.RiseCapsShort.ChainA103
