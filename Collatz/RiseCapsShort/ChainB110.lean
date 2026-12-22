import Collatz.RiseCapsShort.ChainB109

/-!
# Zero-Mathlib Kernel Certificate `ChainB110` (R2 (9040,9054) part 1/5 (1808 steps))
-/

namespace Collatz.RiseCapsShort.ChainB110

open Collatz.RiseCapsKernel

private theorem c2_9040_p1_0_300 : checkR2Fast28Range 9040 9054 0 300 = true := by decide +kernel
private theorem c2_9040_p1_300_600 : checkR2Fast28Range 9040 9054 300 600 = true := by decide +kernel
private theorem c2_9040_p1_600_900 : checkR2Fast28Range 9040 9054 600 900 = true := by decide +kernel
private theorem c2_9040_p1_900_1200 : checkR2Fast28Range 9040 9054 900 1200 = true := by decide +kernel
private theorem c2_9040_p1_1200_1500 : checkR2Fast28Range 9040 9054 1200 1500 = true := by decide +kernel
private theorem c2_9040_p1_1500_1800 : checkR2Fast28Range 9040 9054 1500 1800 = true := by decide +kernel
private theorem c2_9040_p1_1800_1808 : checkR2Fast28Range 9040 9054 1800 1808 = true := by decide +kernel
theorem cert_r2_9040_p1 : CertRange2 9040 9054 0 1808 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p1_0_300) (CertRange2.join (CertRange2.leaf c2_9040_p1_300_600) (CertRange2.leaf c2_9040_p1_600_900))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p1_900_1200) (CertRange2.leaf c2_9040_p1_1200_1500)) (CertRange2.join (CertRange2.leaf c2_9040_p1_1500_1800) (CertRange2.leaf c2_9040_p1_1800_1808))))

end Collatz.RiseCapsShort.ChainB110
