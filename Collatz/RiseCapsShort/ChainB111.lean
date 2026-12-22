import Collatz.RiseCapsShort.ChainB110

/-!
# Zero-Mathlib Kernel Certificate `ChainB111` (R2 (9040,9054) part 3/5 (1808 steps))
-/

namespace Collatz.RiseCapsShort.ChainB111

open Collatz.RiseCapsKernel

private theorem c2_9040_p3_3616_3916 : checkR2Fast28Range 9040 9054 3616 3916 = true := by decide +kernel
private theorem c2_9040_p3_3916_4216 : checkR2Fast28Range 9040 9054 3916 4216 = true := by decide +kernel
private theorem c2_9040_p3_4216_4516 : checkR2Fast28Range 9040 9054 4216 4516 = true := by decide +kernel
private theorem c2_9040_p3_4516_4816 : checkR2Fast28Range 9040 9054 4516 4816 = true := by decide +kernel
private theorem c2_9040_p3_4816_5116 : checkR2Fast28Range 9040 9054 4816 5116 = true := by decide +kernel
private theorem c2_9040_p3_5116_5416 : checkR2Fast28Range 9040 9054 5116 5416 = true := by decide +kernel
private theorem c2_9040_p3_5416_5424 : checkR2Fast28Range 9040 9054 5416 5424 = true := by decide +kernel
theorem cert_r2_9040_p3 : CertRange2 9040 9054 3616 5424 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p3_3616_3916) (CertRange2.join (CertRange2.leaf c2_9040_p3_3916_4216) (CertRange2.leaf c2_9040_p3_4216_4516))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p3_4516_4816) (CertRange2.leaf c2_9040_p3_4816_5116)) (CertRange2.join (CertRange2.leaf c2_9040_p3_5116_5416) (CertRange2.leaf c2_9040_p3_5416_5424))))

end Collatz.RiseCapsShort.ChainB111
