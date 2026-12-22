import Collatz.RiseCapsShort.ChainA076

/-!
# Zero-Mathlib Kernel Certificate `ChainA077` (R2 (9040,9054) part 1/3 (3013 steps))
-/

namespace Collatz.RiseCapsShort.ChainA077

open Collatz.RiseCapsKernel

private theorem c2_9040_p1_0_300 : checkR2Fast28Range 9040 9054 0 300 = true := by decide +kernel
private theorem c2_9040_p1_300_600 : checkR2Fast28Range 9040 9054 300 600 = true := by decide +kernel
private theorem c2_9040_p1_600_900 : checkR2Fast28Range 9040 9054 600 900 = true := by decide +kernel
private theorem c2_9040_p1_900_1200 : checkR2Fast28Range 9040 9054 900 1200 = true := by decide +kernel
private theorem c2_9040_p1_1200_1500 : checkR2Fast28Range 9040 9054 1200 1500 = true := by decide +kernel
private theorem c2_9040_p1_1500_1800 : checkR2Fast28Range 9040 9054 1500 1800 = true := by decide +kernel
private theorem c2_9040_p1_1800_2100 : checkR2Fast28Range 9040 9054 1800 2100 = true := by decide +kernel
private theorem c2_9040_p1_2100_2400 : checkR2Fast28Range 9040 9054 2100 2400 = true := by decide +kernel
private theorem c2_9040_p1_2400_2700 : checkR2Fast28Range 9040 9054 2400 2700 = true := by decide +kernel
private theorem c2_9040_p1_2700_3000 : checkR2Fast28Range 9040 9054 2700 3000 = true := by decide +kernel
private theorem c2_9040_p1_3000_3013 : checkR2Fast28Range 9040 9054 3000 3013 = true := by decide +kernel
theorem cert_r2_9040_p1 : CertRange2 9040 9054 0 3013 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p1_0_300) (CertRange2.leaf c2_9040_p1_300_600)) (CertRange2.join (CertRange2.leaf c2_9040_p1_600_900) (CertRange2.join (CertRange2.leaf c2_9040_p1_900_1200) (CertRange2.leaf c2_9040_p1_1200_1500)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p1_1500_1800) (CertRange2.join (CertRange2.leaf c2_9040_p1_1800_2100) (CertRange2.leaf c2_9040_p1_2100_2400))) (CertRange2.join (CertRange2.leaf c2_9040_p1_2400_2700) (CertRange2.join (CertRange2.leaf c2_9040_p1_2700_3000) (CertRange2.leaf c2_9040_p1_3000_3013)))))

end Collatz.RiseCapsShort.ChainA077
