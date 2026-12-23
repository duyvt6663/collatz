import Collatz.RiseCapsShort.ChainC103

/-!
# Zero-Mathlib Kernel Certificate `ChainC104` (R2 (17985,18007) part 1/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainC104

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
private theorem c2_17985_p1_1899_1998 : checkR2Fast28Range 17985 18007 1899 1998 = true := by decide +kernel
theorem cert_r2_17985_p1 : CertRange2 17985 18007 0 1998 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_0_211) (CertRange2.leaf c2_17985_p1_211_422)) (CertRange2.join (CertRange2.leaf c2_17985_p1_422_633) (CertRange2.join (CertRange2.leaf c2_17985_p1_633_844) (CertRange2.leaf c2_17985_p1_844_1055)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p1_1055_1266) (CertRange2.leaf c2_17985_p1_1266_1477)) (CertRange2.join (CertRange2.leaf c2_17985_p1_1477_1688) (CertRange2.join (CertRange2.leaf c2_17985_p1_1688_1899) (CertRange2.leaf c2_17985_p1_1899_1998)))))

end Collatz.RiseCapsShort.ChainC104
