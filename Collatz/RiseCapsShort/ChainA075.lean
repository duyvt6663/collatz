import Collatz.RiseCapsShort.ChainA074

/-!
# Zero-Mathlib Kernel Certificate `ChainA075` (R2 (24305,24328) part 6/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainA075

open Collatz.RiseCapsKernel

private theorem c2_24305_p6_15191_15347 : checkR2Fast28Range 24305 24328 15191 15347 = true := by decide +kernel
private theorem c2_24305_p6_15347_15503 : checkR2Fast28Range 24305 24328 15347 15503 = true := by decide +kernel
private theorem c2_24305_p6_15503_15659 : checkR2Fast28Range 24305 24328 15503 15659 = true := by decide +kernel
private theorem c2_24305_p6_15659_15815 : checkR2Fast28Range 24305 24328 15659 15815 = true := by decide +kernel
private theorem c2_24305_p6_15815_15971 : checkR2Fast28Range 24305 24328 15815 15971 = true := by decide +kernel
private theorem c2_24305_p6_15971_16127 : checkR2Fast28Range 24305 24328 15971 16127 = true := by decide +kernel
private theorem c2_24305_p6_16127_16283 : checkR2Fast28Range 24305 24328 16127 16283 = true := by decide +kernel
private theorem c2_24305_p6_16283_16439 : checkR2Fast28Range 24305 24328 16283 16439 = true := by decide +kernel
private theorem c2_24305_p6_16439_16595 : checkR2Fast28Range 24305 24328 16439 16595 = true := by decide +kernel
private theorem c2_24305_p6_16595_16751 : checkR2Fast28Range 24305 24328 16595 16751 = true := by decide +kernel
private theorem c2_24305_p6_16751_16907 : checkR2Fast28Range 24305 24328 16751 16907 = true := by decide +kernel
private theorem c2_24305_p6_16907_17063 : checkR2Fast28Range 24305 24328 16907 17063 = true := by decide +kernel
private theorem c2_24305_p6_17063_17219 : checkR2Fast28Range 24305 24328 17063 17219 = true := by decide +kernel
private theorem c2_24305_p6_17219_17375 : checkR2Fast28Range 24305 24328 17219 17375 = true := by decide +kernel
private theorem c2_24305_p6_17375_17531 : checkR2Fast28Range 24305 24328 17375 17531 = true := by decide +kernel
private theorem c2_24305_p6_17531_17687 : checkR2Fast28Range 24305 24328 17531 17687 = true := by decide +kernel
private theorem c2_24305_p6_17687_17843 : checkR2Fast28Range 24305 24328 17687 17843 = true := by decide +kernel
private theorem c2_24305_p6_17843_17999 : checkR2Fast28Range 24305 24328 17843 17999 = true := by decide +kernel
private theorem c2_24305_p6_17999_18155 : checkR2Fast28Range 24305 24328 17999 18155 = true := by decide +kernel
private theorem c2_24305_p6_18155_18229 : checkR2Fast28Range 24305 24328 18155 18229 = true := by decide +kernel
theorem cert_r2_24305_p6 : CertRange2 24305 24328 15191 18229 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_15191_15347) (CertRange2.leaf c2_24305_p6_15347_15503)) (CertRange2.join (CertRange2.leaf c2_24305_p6_15503_15659) (CertRange2.join (CertRange2.leaf c2_24305_p6_15659_15815) (CertRange2.leaf c2_24305_p6_15815_15971)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_15971_16127) (CertRange2.leaf c2_24305_p6_16127_16283)) (CertRange2.join (CertRange2.leaf c2_24305_p6_16283_16439) (CertRange2.join (CertRange2.leaf c2_24305_p6_16439_16595) (CertRange2.leaf c2_24305_p6_16595_16751))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_16751_16907) (CertRange2.leaf c2_24305_p6_16907_17063)) (CertRange2.join (CertRange2.leaf c2_24305_p6_17063_17219) (CertRange2.join (CertRange2.leaf c2_24305_p6_17219_17375) (CertRange2.leaf c2_24305_p6_17375_17531)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_17531_17687) (CertRange2.leaf c2_24305_p6_17687_17843)) (CertRange2.join (CertRange2.leaf c2_24305_p6_17843_17999) (CertRange2.join (CertRange2.leaf c2_24305_p6_17999_18155) (CertRange2.leaf c2_24305_p6_18155_18229))))))

end Collatz.RiseCapsShort.ChainA075
