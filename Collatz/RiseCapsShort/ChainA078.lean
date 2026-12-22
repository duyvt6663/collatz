import Collatz.RiseCapsShort.ChainA077

/-!
# Zero-Mathlib Kernel Certificate `ChainA078` (R2 (17985,18007) part 1/6 (2998 steps))
-/

namespace Collatz.RiseCapsShort.ChainA078

open Collatz.RiseCapsKernel

private theorem c2_17985_p1_0_211 : checkR2Fast28Range 17985 18007 0 211 = true := by decide +kernel
private theorem c2_17985_p1_211_422 : checkR2Fast28Range 17985 18007 211 422 = true := by decide +kernel
private theorem c2_17985_p1_422_633 : checkR2Fast28Range 17985 18007 422 633 = true := by decide +kernel
private theorem c2_17985_p1_633_844 : checkR2Fast28Range 17985 18007 633 844 = true := by decide +kernel
private theorem c2_17985_p1_844_1055 : checkR2Fast28Range 17985 18007 844 1055 = true := by decide +kernel
private theorem c2_17985_p1_1055_1266 : checkR2Fast28Range 17985 18007 1055 1266 = true := by decide +kernel
private theorem c2_17985_p1_1266_1477 : checkR2Fast28Range 17985 18007 1266 1477 = true := by decide +kernel
private theorem c2_17985_p1_1477_1688 : checkR2Fast28Range 17985 18007 1477 1688 = true := by decide +kernel
private theorem c2_17985_p1_1688_1899 : checkR2Fast28Range 17985 18007 1688 1899 = true := by decide +kernel
private theorem c2_17985_p1_1899_2110 : checkR2Fast28Range 17985 18007 1899 2110 = true := by decide +kernel
private theorem c2_17985_p1_2110_2321 : checkR2Fast28Range 17985 18007 2110 2321 = true := by decide +kernel
private theorem c2_17985_p1_2321_2532 : checkR2Fast28Range 17985 18007 2321 2532 = true := by decide +kernel
private theorem c2_17985_p1_2532_2743 : checkR2Fast28Range 17985 18007 2532 2743 = true := by decide +kernel
private theorem c2_17985_p1_2743_2954 : checkR2Fast28Range 17985 18007 2743 2954 = true := by decide +kernel
private theorem c2_17985_p1_2954_2998 : checkR2Fast28Range 17985 18007 2954 2998 = true := by decide +kernel
theorem cert_r2_17985_p1 : CertRange2 17985 18007 0 2998 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_0_211) (CertRange2.join (CertRange2.leaf c2_17985_p1_211_422) (CertRange2.leaf c2_17985_p1_422_633))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_633_844) (CertRange2.leaf c2_17985_p1_844_1055)) (CertRange2.join (CertRange2.leaf c2_17985_p1_1055_1266) (CertRange2.leaf c2_17985_p1_1266_1477)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_1477_1688) (CertRange2.leaf c2_17985_p1_1688_1899)) (CertRange2.join (CertRange2.leaf c2_17985_p1_1899_2110) (CertRange2.leaf c2_17985_p1_2110_2321))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_2321_2532) (CertRange2.leaf c2_17985_p1_2532_2743)) (CertRange2.join (CertRange2.leaf c2_17985_p1_2743_2954) (CertRange2.leaf c2_17985_p1_2954_2998)))))

end Collatz.RiseCapsShort.ChainA078
