import Collatz.RiseCapsShort.ChainA085

/-!
# Zero-Mathlib Kernel Certificate `ChainA086` (R2 (11665,11686) part 2/4 (2916 steps))
-/

namespace Collatz.RiseCapsShort.ChainA086

open Collatz.RiseCapsKernel

private theorem c2_11665_p2_2916_3216 : checkR2Fast28Range 11665 11686 2916 3216 = true := by decide +kernel
private theorem c2_11665_p2_3216_3516 : checkR2Fast28Range 11665 11686 3216 3516 = true := by decide +kernel
private theorem c2_11665_p2_3516_3816 : checkR2Fast28Range 11665 11686 3516 3816 = true := by decide +kernel
private theorem c2_11665_p2_3816_4116 : checkR2Fast28Range 11665 11686 3816 4116 = true := by decide +kernel
private theorem c2_11665_p2_4116_4416 : checkR2Fast28Range 11665 11686 4116 4416 = true := by decide +kernel
private theorem c2_11665_p2_4416_4716 : checkR2Fast28Range 11665 11686 4416 4716 = true := by decide +kernel
private theorem c2_11665_p2_4716_5016 : checkR2Fast28Range 11665 11686 4716 5016 = true := by decide +kernel
private theorem c2_11665_p2_5016_5316 : checkR2Fast28Range 11665 11686 5016 5316 = true := by decide +kernel
private theorem c2_11665_p2_5316_5616 : checkR2Fast28Range 11665 11686 5316 5616 = true := by decide +kernel
private theorem c2_11665_p2_5616_5832 : checkR2Fast28Range 11665 11686 5616 5832 = true := by decide +kernel
theorem cert_r2_11665_p2 : CertRange2 11665 11686 2916 5832 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p2_2916_3216) (CertRange2.leaf c2_11665_p2_3216_3516)) (CertRange2.join (CertRange2.leaf c2_11665_p2_3516_3816) (CertRange2.join (CertRange2.leaf c2_11665_p2_3816_4116) (CertRange2.leaf c2_11665_p2_4116_4416)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p2_4416_4716) (CertRange2.leaf c2_11665_p2_4716_5016)) (CertRange2.join (CertRange2.leaf c2_11665_p2_5016_5316) (CertRange2.join (CertRange2.leaf c2_11665_p2_5316_5616) (CertRange2.leaf c2_11665_p2_5616_5832)))))

end Collatz.RiseCapsShort.ChainA086
