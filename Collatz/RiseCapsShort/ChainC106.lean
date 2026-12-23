import Collatz.RiseCapsShort.ChainC105

/-!
# Zero-Mathlib Kernel Certificate `ChainC106` (R2 (11665,11686) part 4/6 (1945 steps))
-/

namespace Collatz.RiseCapsShort.ChainC106

open Collatz.RiseCapsKernel

private theorem c2_11665_p4_5832_6132 : checkR2Fast28Range 11665 11686 5832 6132 = true := by decide +kernel
private theorem c2_11665_p4_6132_6432 : checkR2Fast28Range 11665 11686 6132 6432 = true := by decide +kernel
private theorem c2_11665_p4_6432_6732 : checkR2Fast28Range 11665 11686 6432 6732 = true := by decide +kernel
private theorem c2_11665_p4_6732_7032 : checkR2Fast28Range 11665 11686 6732 7032 = true := by decide +kernel
private theorem c2_11665_p4_7032_7332 : checkR2Fast28Range 11665 11686 7032 7332 = true := by decide +kernel
private theorem c2_11665_p4_7332_7632 : checkR2Fast28Range 11665 11686 7332 7632 = true := by decide +kernel
private theorem c2_11665_p4_7632_7777 : checkR2Fast28Range 11665 11686 7632 7777 = true := by decide +kernel
theorem cert_r2_11665_p4 : CertRange2 11665 11686 5832 7777 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p4_5832_6132) (CertRange2.join (CertRange2.leaf c2_11665_p4_6132_6432) (CertRange2.leaf c2_11665_p4_6432_6732))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p4_6732_7032) (CertRange2.leaf c2_11665_p4_7032_7332)) (CertRange2.join (CertRange2.leaf c2_11665_p4_7332_7632) (CertRange2.leaf c2_11665_p4_7632_7777))))

end Collatz.RiseCapsShort.ChainC106
