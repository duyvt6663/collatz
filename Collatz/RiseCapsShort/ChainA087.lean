import Collatz.RiseCapsShort.ChainA086

/-!
# Zero-Mathlib Kernel Certificate `ChainA087` (R2 (4273,4292) part 1/2 (2136 steps))
-/

namespace Collatz.RiseCapsShort.ChainA087

open Collatz.RiseCapsKernel

private theorem c2_4273_p1_0_300 : checkR2Fast28Range 4273 4292 0 300 = true := by decide +kernel
private theorem c2_4273_p1_300_600 : checkR2Fast28Range 4273 4292 300 600 = true := by decide +kernel
private theorem c2_4273_p1_600_900 : checkR2Fast28Range 4273 4292 600 900 = true := by decide +kernel
private theorem c2_4273_p1_900_1200 : checkR2Fast28Range 4273 4292 900 1200 = true := by decide +kernel
private theorem c2_4273_p1_1200_1500 : checkR2Fast28Range 4273 4292 1200 1500 = true := by decide +kernel
private theorem c2_4273_p1_1500_1800 : checkR2Fast28Range 4273 4292 1500 1800 = true := by decide +kernel
private theorem c2_4273_p1_1800_2100 : checkR2Fast28Range 4273 4292 1800 2100 = true := by decide +kernel
private theorem c2_4273_p1_2100_2136 : checkR2Fast28Range 4273 4292 2100 2136 = true := by decide +kernel
theorem cert_r2_4273_p1 : CertRange2 4273 4292 0 2136 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_4273_p1_0_300) (CertRange2.leaf c2_4273_p1_300_600)) (CertRange2.join (CertRange2.leaf c2_4273_p1_600_900) (CertRange2.leaf c2_4273_p1_900_1200))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_4273_p1_1200_1500) (CertRange2.leaf c2_4273_p1_1500_1800)) (CertRange2.join (CertRange2.leaf c2_4273_p1_1800_2100) (CertRange2.leaf c2_4273_p1_2100_2136))))

end Collatz.RiseCapsShort.ChainA087
