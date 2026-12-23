import Collatz.RiseCapsShort.ChainA104

/-!
# Zero-Mathlib Kernel Certificate `ChainA105` (R2 (17985,18007) part 3/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainA105

open Collatz.RiseCapsKernel

private theorem c2_17985_p3_3997_4208 : checkR2Fast28Range 17985 18007 3997 4208 = true := by decide +kernel
private theorem c2_17985_p3_4208_4419 : checkR2Fast28Range 17985 18007 4208 4419 = true := by decide +kernel
private theorem c2_17985_p3_4419_4630 : checkR2Fast28Range 17985 18007 4419 4630 = true := by decide +kernel
private theorem c2_17985_p3_4630_4841 : checkR2Fast28Range 17985 18007 4630 4841 = true := by decide +kernel
private theorem c2_17985_p3_4841_5052 : checkR2Fast28Range 17985 18007 4841 5052 = true := by decide +kernel
private theorem c2_17985_p3_5052_5263 : checkR2Fast28Range 17985 18007 5052 5263 = true := by decide +kernel
private theorem c2_17985_p3_5263_5474 : checkR2Fast28Range 17985 18007 5263 5474 = true := by decide +kernel
private theorem c2_17985_p3_5474_5685 : checkR2Fast28Range 17985 18007 5474 5685 = true := by decide +kernel
private theorem c2_17985_p3_5685_5896 : checkR2Fast28Range 17985 18007 5685 5896 = true := by decide +kernel
private theorem c2_17985_p3_5896_5995 : checkR2Fast28Range 17985 18007 5896 5995 = true := by decide +kernel
theorem cert_r2_17985_p3 : CertRange2 17985 18007 3997 5995 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_3997_4208) (CertRange2.leaf c2_17985_p3_4208_4419)) (CertRange2.join (CertRange2.leaf c2_17985_p3_4419_4630) (CertRange2.join (CertRange2.leaf c2_17985_p3_4630_4841) (CertRange2.leaf c2_17985_p3_4841_5052)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_5052_5263) (CertRange2.leaf c2_17985_p3_5263_5474)) (CertRange2.join (CertRange2.leaf c2_17985_p3_5474_5685) (CertRange2.join (CertRange2.leaf c2_17985_p3_5685_5896) (CertRange2.leaf c2_17985_p3_5896_5995)))))

end Collatz.RiseCapsShort.ChainA105
