import Collatz.RiseCapsShort.ChainA105

/-!
# Zero-Mathlib Kernel Certificate `ChainA106` (R2 (17985,18007) part 7/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainA106

open Collatz.RiseCapsKernel

private theorem c2_17985_p7_11990_12201 : checkR2Fast28Range 17985 18007 11990 12201 = true := by decide +kernel
private theorem c2_17985_p7_12201_12412 : checkR2Fast28Range 17985 18007 12201 12412 = true := by decide +kernel
private theorem c2_17985_p7_12412_12623 : checkR2Fast28Range 17985 18007 12412 12623 = true := by decide +kernel
private theorem c2_17985_p7_12623_12834 : checkR2Fast28Range 17985 18007 12623 12834 = true := by decide +kernel
private theorem c2_17985_p7_12834_13045 : checkR2Fast28Range 17985 18007 12834 13045 = true := by decide +kernel
private theorem c2_17985_p7_13045_13256 : checkR2Fast28Range 17985 18007 13045 13256 = true := by decide +kernel
private theorem c2_17985_p7_13256_13467 : checkR2Fast28Range 17985 18007 13256 13467 = true := by decide +kernel
private theorem c2_17985_p7_13467_13678 : checkR2Fast28Range 17985 18007 13467 13678 = true := by decide +kernel
private theorem c2_17985_p7_13678_13889 : checkR2Fast28Range 17985 18007 13678 13889 = true := by decide +kernel
private theorem c2_17985_p7_13889_13988 : checkR2Fast28Range 17985 18007 13889 13988 = true := by decide +kernel
theorem cert_r2_17985_p7 : CertRange2 17985 18007 11990 13988 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p7_11990_12201) (CertRange2.leaf c2_17985_p7_12201_12412)) (CertRange2.join (CertRange2.leaf c2_17985_p7_12412_12623) (CertRange2.join (CertRange2.leaf c2_17985_p7_12623_12834) (CertRange2.leaf c2_17985_p7_12834_13045)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p7_13045_13256) (CertRange2.leaf c2_17985_p7_13256_13467)) (CertRange2.join (CertRange2.leaf c2_17985_p7_13467_13678) (CertRange2.join (CertRange2.leaf c2_17985_p7_13678_13889) (CertRange2.leaf c2_17985_p7_13889_13988)))))

end Collatz.RiseCapsShort.ChainA106
