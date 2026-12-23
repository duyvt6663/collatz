import Collatz.RiseCapsShort.ChainC108

/-!
# Zero-Mathlib Kernel Certificate `ChainC109` (R2 (5613,5626) part 3/3 (1871 steps))
-/

namespace Collatz.RiseCapsShort.ChainC109

open Collatz.RiseCapsKernel

private theorem c2_5613_p3_3742_4042 : checkR2Fast28Range 5613 5626 3742 4042 = true := by decide +kernel
private theorem c2_5613_p3_4042_4342 : checkR2Fast28Range 5613 5626 4042 4342 = true := by decide +kernel
private theorem c2_5613_p3_4342_4642 : checkR2Fast28Range 5613 5626 4342 4642 = true := by decide +kernel
private theorem c2_5613_p3_4642_4942 : checkR2Fast28Range 5613 5626 4642 4942 = true := by decide +kernel
private theorem c2_5613_p3_4942_5242 : checkR2Fast28Range 5613 5626 4942 5242 = true := by decide +kernel
private theorem c2_5613_p3_5242_5542 : checkR2Fast28Range 5613 5626 5242 5542 = true := by decide +kernel
private theorem c2_5613_p3_5542_5613 : checkR2Fast28Range 5613 5626 5542 5613 = true := by decide +kernel
theorem cert_r2_5613_p3 : CertRange2 5613 5626 3742 5613 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p3_3742_4042) (CertRange2.join (CertRange2.leaf c2_5613_p3_4042_4342) (CertRange2.leaf c2_5613_p3_4342_4642))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p3_4642_4942) (CertRange2.leaf c2_5613_p3_4942_5242)) (CertRange2.join (CertRange2.leaf c2_5613_p3_5242_5542) (CertRange2.leaf c2_5613_p3_5542_5613))))

end Collatz.RiseCapsShort.ChainC109
