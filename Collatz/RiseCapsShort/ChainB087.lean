import Collatz.RiseCapsShort.ChainB086

/-!
# Zero-Mathlib Kernel Certificate `ChainB087` (R2 (4273,4292) part 2/2 (2137 steps))
-/

namespace Collatz.RiseCapsShort.ChainB087

open Collatz.RiseCapsKernel

private theorem c2_4273_p2_2136_2436 : checkR2Fast28Range 4273 4292 2136 2436 = true := by decide +kernel
private theorem c2_4273_p2_2436_2736 : checkR2Fast28Range 4273 4292 2436 2736 = true := by decide +kernel
private theorem c2_4273_p2_2736_3036 : checkR2Fast28Range 4273 4292 2736 3036 = true := by decide +kernel
private theorem c2_4273_p2_3036_3336 : checkR2Fast28Range 4273 4292 3036 3336 = true := by decide +kernel
private theorem c2_4273_p2_3336_3636 : checkR2Fast28Range 4273 4292 3336 3636 = true := by decide +kernel
private theorem c2_4273_p2_3636_3936 : checkR2Fast28Range 4273 4292 3636 3936 = true := by decide +kernel
private theorem c2_4273_p2_3936_4236 : checkR2Fast28Range 4273 4292 3936 4236 = true := by decide +kernel
private theorem c2_4273_p2_4236_4273 : checkR2Fast28Range 4273 4292 4236 4273 = true := by decide +kernel
theorem cert_r2_4273_p2 : CertRange2 4273 4292 2136 4273 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_4273_p2_2136_2436) (CertRange2.leaf c2_4273_p2_2436_2736)) (CertRange2.join (CertRange2.leaf c2_4273_p2_2736_3036) (CertRange2.leaf c2_4273_p2_3036_3336))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_4273_p2_3336_3636) (CertRange2.leaf c2_4273_p2_3636_3936)) (CertRange2.join (CertRange2.leaf c2_4273_p2_3936_4236) (CertRange2.leaf c2_4273_p2_4236_4273))))

end Collatz.RiseCapsShort.ChainB087
