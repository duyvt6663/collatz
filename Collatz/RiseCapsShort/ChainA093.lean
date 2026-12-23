import Collatz.RiseCapsShort.ChainA092

/-!
# Zero-Mathlib Kernel Certificate `ChainA093` (R2 (37763,37775) part 7/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainA093

open Collatz.RiseCapsKernel

private theorem c2_37763_p7_12588_12688 : checkR2Fast28Range 37763 37775 12588 12688 = true := by decide +kernel
private theorem c2_37763_p7_12688_12788 : checkR2Fast28Range 37763 37775 12688 12788 = true := by decide +kernel
private theorem c2_37763_p7_12788_12888 : checkR2Fast28Range 37763 37775 12788 12888 = true := by decide +kernel
private theorem c2_37763_p7_12888_12988 : checkR2Fast28Range 37763 37775 12888 12988 = true := by decide +kernel
private theorem c2_37763_p7_12988_13088 : checkR2Fast28Range 37763 37775 12988 13088 = true := by decide +kernel
private theorem c2_37763_p7_13088_13188 : checkR2Fast28Range 37763 37775 13088 13188 = true := by decide +kernel
private theorem c2_37763_p7_13188_13288 : checkR2Fast28Range 37763 37775 13188 13288 = true := by decide +kernel
private theorem c2_37763_p7_13288_13388 : checkR2Fast28Range 37763 37775 13288 13388 = true := by decide +kernel
private theorem c2_37763_p7_13388_13488 : checkR2Fast28Range 37763 37775 13388 13488 = true := by decide +kernel
private theorem c2_37763_p7_13488_13588 : checkR2Fast28Range 37763 37775 13488 13588 = true := by decide +kernel
private theorem c2_37763_p7_13588_13688 : checkR2Fast28Range 37763 37775 13588 13688 = true := by decide +kernel
private theorem c2_37763_p7_13688_13788 : checkR2Fast28Range 37763 37775 13688 13788 = true := by decide +kernel
private theorem c2_37763_p7_13788_13888 : checkR2Fast28Range 37763 37775 13788 13888 = true := by decide +kernel
private theorem c2_37763_p7_13888_13988 : checkR2Fast28Range 37763 37775 13888 13988 = true := by decide +kernel
private theorem c2_37763_p7_13988_14088 : checkR2Fast28Range 37763 37775 13988 14088 = true := by decide +kernel
private theorem c2_37763_p7_14088_14188 : checkR2Fast28Range 37763 37775 14088 14188 = true := by decide +kernel
private theorem c2_37763_p7_14188_14288 : checkR2Fast28Range 37763 37775 14188 14288 = true := by decide +kernel
private theorem c2_37763_p7_14288_14388 : checkR2Fast28Range 37763 37775 14288 14388 = true := by decide +kernel
private theorem c2_37763_p7_14388_14488 : checkR2Fast28Range 37763 37775 14388 14488 = true := by decide +kernel
private theorem c2_37763_p7_14488_14588 : checkR2Fast28Range 37763 37775 14488 14588 = true := by decide +kernel
private theorem c2_37763_p7_14588_14686 : checkR2Fast28Range 37763 37775 14588 14686 = true := by decide +kernel
theorem cert_r2_37763_p7 : CertRange2 37763 37775 12588 14686 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p7_12588_12688) (CertRange2.leaf c2_37763_p7_12688_12788)) (CertRange2.join (CertRange2.leaf c2_37763_p7_12788_12888) (CertRange2.join (CertRange2.leaf c2_37763_p7_12888_12988) (CertRange2.leaf c2_37763_p7_12988_13088)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p7_13088_13188) (CertRange2.leaf c2_37763_p7_13188_13288)) (CertRange2.join (CertRange2.leaf c2_37763_p7_13288_13388) (CertRange2.join (CertRange2.leaf c2_37763_p7_13388_13488) (CertRange2.leaf c2_37763_p7_13488_13588))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p7_13588_13688) (CertRange2.leaf c2_37763_p7_13688_13788)) (CertRange2.join (CertRange2.leaf c2_37763_p7_13788_13888) (CertRange2.join (CertRange2.leaf c2_37763_p7_13888_13988) (CertRange2.leaf c2_37763_p7_13988_14088)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p7_14088_14188) (CertRange2.join (CertRange2.leaf c2_37763_p7_14188_14288) (CertRange2.leaf c2_37763_p7_14288_14388))) (CertRange2.join (CertRange2.leaf c2_37763_p7_14388_14488) (CertRange2.join (CertRange2.leaf c2_37763_p7_14488_14588) (CertRange2.leaf c2_37763_p7_14588_14686))))))

end Collatz.RiseCapsShort.ChainA093
