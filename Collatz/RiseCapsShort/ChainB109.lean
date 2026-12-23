import Collatz.RiseCapsShort.ChainB108

/-!
# Zero-Mathlib Kernel Certificate `ChainB109` (R2 (5613,5626) part 2/3 (1871 steps))
-/

namespace Collatz.RiseCapsShort.ChainB109

open Collatz.RiseCapsKernel

private theorem c2_5613_p2_1871_2171 : checkR2Fast28Range 5613 5626 1871 2171 = true := by decide +kernel
private theorem c2_5613_p2_2171_2471 : checkR2Fast28Range 5613 5626 2171 2471 = true := by decide +kernel
private theorem c2_5613_p2_2471_2771 : checkR2Fast28Range 5613 5626 2471 2771 = true := by decide +kernel
private theorem c2_5613_p2_2771_3071 : checkR2Fast28Range 5613 5626 2771 3071 = true := by decide +kernel
private theorem c2_5613_p2_3071_3371 : checkR2Fast28Range 5613 5626 3071 3371 = true := by decide +kernel
private theorem c2_5613_p2_3371_3671 : checkR2Fast28Range 5613 5626 3371 3671 = true := by decide +kernel
private theorem c2_5613_p2_3671_3742 : checkR2Fast28Range 5613 5626 3671 3742 = true := by decide +kernel
theorem cert_r2_5613_p2 : CertRange2 5613 5626 1871 3742 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p2_1871_2171) (CertRange2.join (CertRange2.leaf c2_5613_p2_2171_2471) (CertRange2.leaf c2_5613_p2_2471_2771))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p2_2771_3071) (CertRange2.leaf c2_5613_p2_3071_3371)) (CertRange2.join (CertRange2.leaf c2_5613_p2_3371_3671) (CertRange2.leaf c2_5613_p2_3671_3742))))

end Collatz.RiseCapsShort.ChainB109
