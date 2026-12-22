import Collatz.RiseCapsShort.ChainB074

/-!
# Zero-Mathlib Kernel Certificate `ChainB075` (R2 (24305,24328) part 7/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainB075

open Collatz.RiseCapsKernel

private theorem c2_24305_p7_18229_18385 : checkR2Fast28Range 24305 24328 18229 18385 = true := by decide +kernel
private theorem c2_24305_p7_18385_18541 : checkR2Fast28Range 24305 24328 18385 18541 = true := by decide +kernel
private theorem c2_24305_p7_18541_18697 : checkR2Fast28Range 24305 24328 18541 18697 = true := by decide +kernel
private theorem c2_24305_p7_18697_18853 : checkR2Fast28Range 24305 24328 18697 18853 = true := by decide +kernel
private theorem c2_24305_p7_18853_19009 : checkR2Fast28Range 24305 24328 18853 19009 = true := by decide +kernel
private theorem c2_24305_p7_19009_19165 : checkR2Fast28Range 24305 24328 19009 19165 = true := by decide +kernel
private theorem c2_24305_p7_19165_19321 : checkR2Fast28Range 24305 24328 19165 19321 = true := by decide +kernel
private theorem c2_24305_p7_19321_19477 : checkR2Fast28Range 24305 24328 19321 19477 = true := by decide +kernel
private theorem c2_24305_p7_19477_19633 : checkR2Fast28Range 24305 24328 19477 19633 = true := by decide +kernel
private theorem c2_24305_p7_19633_19789 : checkR2Fast28Range 24305 24328 19633 19789 = true := by decide +kernel
private theorem c2_24305_p7_19789_19945 : checkR2Fast28Range 24305 24328 19789 19945 = true := by decide +kernel
private theorem c2_24305_p7_19945_20101 : checkR2Fast28Range 24305 24328 19945 20101 = true := by decide +kernel
private theorem c2_24305_p7_20101_20257 : checkR2Fast28Range 24305 24328 20101 20257 = true := by decide +kernel
private theorem c2_24305_p7_20257_20413 : checkR2Fast28Range 24305 24328 20257 20413 = true := by decide +kernel
private theorem c2_24305_p7_20413_20569 : checkR2Fast28Range 24305 24328 20413 20569 = true := by decide +kernel
private theorem c2_24305_p7_20569_20725 : checkR2Fast28Range 24305 24328 20569 20725 = true := by decide +kernel
private theorem c2_24305_p7_20725_20881 : checkR2Fast28Range 24305 24328 20725 20881 = true := by decide +kernel
private theorem c2_24305_p7_20881_21037 : checkR2Fast28Range 24305 24328 20881 21037 = true := by decide +kernel
private theorem c2_24305_p7_21037_21193 : checkR2Fast28Range 24305 24328 21037 21193 = true := by decide +kernel
private theorem c2_24305_p7_21193_21267 : checkR2Fast28Range 24305 24328 21193 21267 = true := by decide +kernel
theorem cert_r2_24305_p7 : CertRange2 24305 24328 18229 21267 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_18229_18385) (CertRange2.leaf c2_24305_p7_18385_18541)) (CertRange2.join (CertRange2.leaf c2_24305_p7_18541_18697) (CertRange2.join (CertRange2.leaf c2_24305_p7_18697_18853) (CertRange2.leaf c2_24305_p7_18853_19009)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_19009_19165) (CertRange2.leaf c2_24305_p7_19165_19321)) (CertRange2.join (CertRange2.leaf c2_24305_p7_19321_19477) (CertRange2.join (CertRange2.leaf c2_24305_p7_19477_19633) (CertRange2.leaf c2_24305_p7_19633_19789))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_19789_19945) (CertRange2.leaf c2_24305_p7_19945_20101)) (CertRange2.join (CertRange2.leaf c2_24305_p7_20101_20257) (CertRange2.join (CertRange2.leaf c2_24305_p7_20257_20413) (CertRange2.leaf c2_24305_p7_20413_20569)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_20569_20725) (CertRange2.leaf c2_24305_p7_20725_20881)) (CertRange2.join (CertRange2.leaf c2_24305_p7_20881_21037) (CertRange2.join (CertRange2.leaf c2_24305_p7_21037_21193) (CertRange2.leaf c2_24305_p7_21193_21267))))))

end Collatz.RiseCapsShort.ChainB075
