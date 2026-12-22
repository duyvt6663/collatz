import Collatz.RiseCapsShort.ChainB106

/-!
# Zero-Mathlib Kernel Certificate `ChainB107` (R2 (11665,11686) part 2/6 (1944 steps))
-/

namespace Collatz.RiseCapsShort.ChainB107

open Collatz.RiseCapsKernel

private theorem c2_11665_p2_1944_2244 : checkR2Fast28Range 11665 11686 1944 2244 = true := by decide +kernel
private theorem c2_11665_p2_2244_2544 : checkR2Fast28Range 11665 11686 2244 2544 = true := by decide +kernel
private theorem c2_11665_p2_2544_2844 : checkR2Fast28Range 11665 11686 2544 2844 = true := by decide +kernel
private theorem c2_11665_p2_2844_3144 : checkR2Fast28Range 11665 11686 2844 3144 = true := by decide +kernel
private theorem c2_11665_p2_3144_3444 : checkR2Fast28Range 11665 11686 3144 3444 = true := by decide +kernel
private theorem c2_11665_p2_3444_3744 : checkR2Fast28Range 11665 11686 3444 3744 = true := by decide +kernel
private theorem c2_11665_p2_3744_3888 : checkR2Fast28Range 11665 11686 3744 3888 = true := by decide +kernel
theorem cert_r2_11665_p2 : CertRange2 11665 11686 1944 3888 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p2_1944_2244) (CertRange2.join (CertRange2.leaf c2_11665_p2_2244_2544) (CertRange2.leaf c2_11665_p2_2544_2844))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p2_2844_3144) (CertRange2.leaf c2_11665_p2_3144_3444)) (CertRange2.join (CertRange2.leaf c2_11665_p2_3444_3744) (CertRange2.leaf c2_11665_p2_3744_3888))))

end Collatz.RiseCapsShort.ChainB107
