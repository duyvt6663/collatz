import Collatz.RiseCapsShort.ChainC104

/-!
# Zero-Mathlib Kernel Certificate `ChainC105` (R2 (17985,18007) part 6/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainC105

open Collatz.RiseCapsKernel

private theorem c2_17985_p6_9992_10203 : checkR2Fast28Range 17985 18007 9992 10203 = true := by decide +kernel
private theorem c2_17985_p6_10203_10414 : checkR2Fast28Range 17985 18007 10203 10414 = true := by decide +kernel
private theorem c2_17985_p6_10414_10625 : checkR2Fast28Range 17985 18007 10414 10625 = true := by decide +kernel
private theorem c2_17985_p6_10625_10836 : checkR2Fast28Range 17985 18007 10625 10836 = true := by decide +kernel
private theorem c2_17985_p6_10836_11047 : checkR2Fast28Range 17985 18007 10836 11047 = true := by decide +kernel
private theorem c2_17985_p6_11047_11258 : checkR2Fast28Range 17985 18007 11047 11258 = true := by decide +kernel
private theorem c2_17985_p6_11258_11469 : checkR2Fast28Range 17985 18007 11258 11469 = true := by decide +kernel
private theorem c2_17985_p6_11469_11680 : checkR2Fast28Range 17985 18007 11469 11680 = true := by decide +kernel
private theorem c2_17985_p6_11680_11891 : checkR2Fast28Range 17985 18007 11680 11891 = true := by decide +kernel
private theorem c2_17985_p6_11891_11990 : checkR2Fast28Range 17985 18007 11891 11990 = true := by decide +kernel
theorem cert_r2_17985_p6 : CertRange2 17985 18007 9992 11990 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_9992_10203) (CertRange2.leaf c2_17985_p6_10203_10414)) (CertRange2.join (CertRange2.leaf c2_17985_p6_10414_10625) (CertRange2.join (CertRange2.leaf c2_17985_p6_10625_10836) (CertRange2.leaf c2_17985_p6_10836_11047)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_11047_11258) (CertRange2.leaf c2_17985_p6_11258_11469)) (CertRange2.join (CertRange2.leaf c2_17985_p6_11469_11680) (CertRange2.join (CertRange2.leaf c2_17985_p6_11680_11891) (CertRange2.leaf c2_17985_p6_11891_11990)))))

end Collatz.RiseCapsShort.ChainC105
