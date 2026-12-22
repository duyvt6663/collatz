import Collatz.RiseCapsShort.ChainB078

/-!
# Zero-Mathlib Kernel Certificate `ChainB079` (R2 (17985,18007) part 2/6 (2997 steps))
-/

namespace Collatz.RiseCapsShort.ChainB079

open Collatz.RiseCapsKernel

private theorem c2_17985_p2_2998_3209 : checkR2Fast28Range 17985 18007 2998 3209 = true := by decide +kernel
private theorem c2_17985_p2_3209_3420 : checkR2Fast28Range 17985 18007 3209 3420 = true := by decide +kernel
private theorem c2_17985_p2_3420_3631 : checkR2Fast28Range 17985 18007 3420 3631 = true := by decide +kernel
private theorem c2_17985_p2_3631_3842 : checkR2Fast28Range 17985 18007 3631 3842 = true := by decide +kernel
private theorem c2_17985_p2_3842_4053 : checkR2Fast28Range 17985 18007 3842 4053 = true := by decide +kernel
private theorem c2_17985_p2_4053_4264 : checkR2Fast28Range 17985 18007 4053 4264 = true := by decide +kernel
private theorem c2_17985_p2_4264_4475 : checkR2Fast28Range 17985 18007 4264 4475 = true := by decide +kernel
private theorem c2_17985_p2_4475_4686 : checkR2Fast28Range 17985 18007 4475 4686 = true := by decide +kernel
private theorem c2_17985_p2_4686_4897 : checkR2Fast28Range 17985 18007 4686 4897 = true := by decide +kernel
private theorem c2_17985_p2_4897_5108 : checkR2Fast28Range 17985 18007 4897 5108 = true := by decide +kernel
private theorem c2_17985_p2_5108_5319 : checkR2Fast28Range 17985 18007 5108 5319 = true := by decide +kernel
private theorem c2_17985_p2_5319_5530 : checkR2Fast28Range 17985 18007 5319 5530 = true := by decide +kernel
private theorem c2_17985_p2_5530_5741 : checkR2Fast28Range 17985 18007 5530 5741 = true := by decide +kernel
private theorem c2_17985_p2_5741_5952 : checkR2Fast28Range 17985 18007 5741 5952 = true := by decide +kernel
private theorem c2_17985_p2_5952_5995 : checkR2Fast28Range 17985 18007 5952 5995 = true := by decide +kernel
theorem cert_r2_17985_p2 : CertRange2 17985 18007 2998 5995 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_2998_3209) (CertRange2.join (CertRange2.leaf c2_17985_p2_3209_3420) (CertRange2.leaf c2_17985_p2_3420_3631))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_3631_3842) (CertRange2.leaf c2_17985_p2_3842_4053)) (CertRange2.join (CertRange2.leaf c2_17985_p2_4053_4264) (CertRange2.leaf c2_17985_p2_4264_4475)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_4475_4686) (CertRange2.leaf c2_17985_p2_4686_4897)) (CertRange2.join (CertRange2.leaf c2_17985_p2_4897_5108) (CertRange2.leaf c2_17985_p2_5108_5319))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_5319_5530) (CertRange2.leaf c2_17985_p2_5530_5741)) (CertRange2.join (CertRange2.leaf c2_17985_p2_5741_5952) (CertRange2.leaf c2_17985_p2_5952_5995)))))

end Collatz.RiseCapsShort.ChainB079
