import Collatz.RiseCapsShort.ChainA084

/-!
# Zero-Mathlib Kernel Certificate `ChainA085` (R2 (11665,11686) part 3/4 (2917 steps))
-/

namespace Collatz.RiseCapsShort.ChainA085

open Collatz.RiseCapsKernel

private theorem c2_11665_p3_5832_6132 : checkR2Fast28Range 11665 11686 5832 6132 = true := by decide +kernel
private theorem c2_11665_p3_6132_6432 : checkR2Fast28Range 11665 11686 6132 6432 = true := by decide +kernel
private theorem c2_11665_p3_6432_6732 : checkR2Fast28Range 11665 11686 6432 6732 = true := by decide +kernel
private theorem c2_11665_p3_6732_7032 : checkR2Fast28Range 11665 11686 6732 7032 = true := by decide +kernel
private theorem c2_11665_p3_7032_7332 : checkR2Fast28Range 11665 11686 7032 7332 = true := by decide +kernel
private theorem c2_11665_p3_7332_7632 : checkR2Fast28Range 11665 11686 7332 7632 = true := by decide +kernel
private theorem c2_11665_p3_7632_7932 : checkR2Fast28Range 11665 11686 7632 7932 = true := by decide +kernel
private theorem c2_11665_p3_7932_8232 : checkR2Fast28Range 11665 11686 7932 8232 = true := by decide +kernel
private theorem c2_11665_p3_8232_8532 : checkR2Fast28Range 11665 11686 8232 8532 = true := by decide +kernel
private theorem c2_11665_p3_8532_8749 : checkR2Fast28Range 11665 11686 8532 8749 = true := by decide +kernel
theorem cert_r2_11665_p3 : CertRange2 11665 11686 5832 8749 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p3_5832_6132) (CertRange2.leaf c2_11665_p3_6132_6432)) (CertRange2.join (CertRange2.leaf c2_11665_p3_6432_6732) (CertRange2.join (CertRange2.leaf c2_11665_p3_6732_7032) (CertRange2.leaf c2_11665_p3_7032_7332)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p3_7332_7632) (CertRange2.leaf c2_11665_p3_7632_7932)) (CertRange2.join (CertRange2.leaf c2_11665_p3_7932_8232) (CertRange2.join (CertRange2.leaf c2_11665_p3_8232_8532) (CertRange2.leaf c2_11665_p3_8532_8749)))))

end Collatz.RiseCapsShort.ChainA085
