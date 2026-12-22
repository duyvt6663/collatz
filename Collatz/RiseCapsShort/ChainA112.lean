import Collatz.RiseCapsShort.ChainA111

/-!
# Zero-Mathlib Kernel Certificate `ChainA112` (R2 (6978,6997) part 3/4 (1745 steps))
-/

namespace Collatz.RiseCapsShort.ChainA112

open Collatz.RiseCapsKernel

private theorem c2_6978_p3_3489_3789 : checkR2Fast28Range 6978 6997 3489 3789 = true := by decide +kernel
private theorem c2_6978_p3_3789_4089 : checkR2Fast28Range 6978 6997 3789 4089 = true := by decide +kernel
private theorem c2_6978_p3_4089_4389 : checkR2Fast28Range 6978 6997 4089 4389 = true := by decide +kernel
private theorem c2_6978_p3_4389_4689 : checkR2Fast28Range 6978 6997 4389 4689 = true := by decide +kernel
private theorem c2_6978_p3_4689_4989 : checkR2Fast28Range 6978 6997 4689 4989 = true := by decide +kernel
private theorem c2_6978_p3_4989_5234 : checkR2Fast28Range 6978 6997 4989 5234 = true := by decide +kernel
theorem cert_r2_6978_p3 : CertRange2 6978 6997 3489 5234 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p3_3489_3789) (CertRange2.join (CertRange2.leaf c2_6978_p3_3789_4089) (CertRange2.leaf c2_6978_p3_4089_4389))) (CertRange2.join (CertRange2.leaf c2_6978_p3_4389_4689) (CertRange2.join (CertRange2.leaf c2_6978_p3_4689_4989) (CertRange2.leaf c2_6978_p3_4989_5234))))

end Collatz.RiseCapsShort.ChainA112
