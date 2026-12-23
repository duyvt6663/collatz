import Collatz.RiseCapsShort.ChainC102

/-!
# Zero-Mathlib Kernel Certificate `ChainC103` (R2 (17985,18007) part 2/9 (1999 steps))
-/

namespace Collatz.RiseCapsShort.ChainC103

open Collatz.RiseCapsKernel

private theorem c2_17985_p2_1998_2209 : checkR2Fast28Range 17985 18007 1998 2209 = true := by decide +kernel
private theorem c2_17985_p2_2209_2420 : checkR2Fast28Range 17985 18007 2209 2420 = true := by decide +kernel
private theorem c2_17985_p2_2420_2631 : checkR2Fast28Range 17985 18007 2420 2631 = true := by decide +kernel
private theorem c2_17985_p2_2631_2842 : checkR2Fast28Range 17985 18007 2631 2842 = true := by decide +kernel
private theorem c2_17985_p2_2842_3053 : checkR2Fast28Range 17985 18007 2842 3053 = true := by decide +kernel
private theorem c2_17985_p2_3053_3264 : checkR2Fast28Range 17985 18007 3053 3264 = true := by decide +kernel
private theorem c2_17985_p2_3264_3475 : checkR2Fast28Range 17985 18007 3264 3475 = true := by decide +kernel
private theorem c2_17985_p2_3475_3686 : checkR2Fast28Range 17985 18007 3475 3686 = true := by decide +kernel
private theorem c2_17985_p2_3686_3897 : checkR2Fast28Range 17985 18007 3686 3897 = true := by decide +kernel
private theorem c2_17985_p2_3897_3997 : checkR2Fast28Range 17985 18007 3897 3997 = true := by decide +kernel
theorem cert_r2_17985_p2 : CertRange2 17985 18007 1998 3997 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_1998_2209) (CertRange2.leaf c2_17985_p2_2209_2420)) (CertRange2.join (CertRange2.leaf c2_17985_p2_2420_2631) (CertRange2.join (CertRange2.leaf c2_17985_p2_2631_2842) (CertRange2.leaf c2_17985_p2_2842_3053)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p2_3053_3264) (CertRange2.leaf c2_17985_p2_3264_3475)) (CertRange2.join (CertRange2.leaf c2_17985_p2_3475_3686) (CertRange2.join (CertRange2.leaf c2_17985_p2_3686_3897) (CertRange2.leaf c2_17985_p2_3897_3997)))))

end Collatz.RiseCapsShort.ChainC103
