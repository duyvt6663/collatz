import Collatz.RiseCapsShort.ChainB075

/-!
# Zero-Mathlib Kernel Certificate `ChainB076` (R2 (9040,9054) part 2/3 (3014 steps))
-/

namespace Collatz.RiseCapsShort.ChainB076

open Collatz.RiseCapsKernel

private theorem c2_9040_p2_3013_3313 : checkR2Fast28Range 9040 9054 3013 3313 = true := by decide +kernel
private theorem c2_9040_p2_3313_3613 : checkR2Fast28Range 9040 9054 3313 3613 = true := by decide +kernel
private theorem c2_9040_p2_3613_3913 : checkR2Fast28Range 9040 9054 3613 3913 = true := by decide +kernel
private theorem c2_9040_p2_3913_4213 : checkR2Fast28Range 9040 9054 3913 4213 = true := by decide +kernel
private theorem c2_9040_p2_4213_4513 : checkR2Fast28Range 9040 9054 4213 4513 = true := by decide +kernel
private theorem c2_9040_p2_4513_4813 : checkR2Fast28Range 9040 9054 4513 4813 = true := by decide +kernel
private theorem c2_9040_p2_4813_5113 : checkR2Fast28Range 9040 9054 4813 5113 = true := by decide +kernel
private theorem c2_9040_p2_5113_5413 : checkR2Fast28Range 9040 9054 5113 5413 = true := by decide +kernel
private theorem c2_9040_p2_5413_5713 : checkR2Fast28Range 9040 9054 5413 5713 = true := by decide +kernel
private theorem c2_9040_p2_5713_6013 : checkR2Fast28Range 9040 9054 5713 6013 = true := by decide +kernel
private theorem c2_9040_p2_6013_6027 : checkR2Fast28Range 9040 9054 6013 6027 = true := by decide +kernel
theorem cert_r2_9040_p2 : CertRange2 9040 9054 3013 6027 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p2_3013_3313) (CertRange2.leaf c2_9040_p2_3313_3613)) (CertRange2.join (CertRange2.leaf c2_9040_p2_3613_3913) (CertRange2.join (CertRange2.leaf c2_9040_p2_3913_4213) (CertRange2.leaf c2_9040_p2_4213_4513)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p2_4513_4813) (CertRange2.join (CertRange2.leaf c2_9040_p2_4813_5113) (CertRange2.leaf c2_9040_p2_5113_5413))) (CertRange2.join (CertRange2.leaf c2_9040_p2_5413_5713) (CertRange2.join (CertRange2.leaf c2_9040_p2_5713_6013) (CertRange2.leaf c2_9040_p2_6013_6027)))))

end Collatz.RiseCapsShort.ChainB076
