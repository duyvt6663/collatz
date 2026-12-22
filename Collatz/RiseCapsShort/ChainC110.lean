import Collatz.RiseCapsShort.ChainC109

/-!
# Zero-Mathlib Kernel Certificate `ChainC110` (R2 (9040,9054) part 2/5 (1808 steps))
-/

namespace Collatz.RiseCapsShort.ChainC110

open Collatz.RiseCapsKernel

private theorem c2_9040_p2_1808_2108 : checkR2Fast28Range 9040 9054 1808 2108 = true := by decide +kernel
private theorem c2_9040_p2_2108_2408 : checkR2Fast28Range 9040 9054 2108 2408 = true := by decide +kernel
private theorem c2_9040_p2_2408_2708 : checkR2Fast28Range 9040 9054 2408 2708 = true := by decide +kernel
private theorem c2_9040_p2_2708_3008 : checkR2Fast28Range 9040 9054 2708 3008 = true := by decide +kernel
private theorem c2_9040_p2_3008_3308 : checkR2Fast28Range 9040 9054 3008 3308 = true := by decide +kernel
private theorem c2_9040_p2_3308_3608 : checkR2Fast28Range 9040 9054 3308 3608 = true := by decide +kernel
private theorem c2_9040_p2_3608_3616 : checkR2Fast28Range 9040 9054 3608 3616 = true := by decide +kernel
theorem cert_r2_9040_p2 : CertRange2 9040 9054 1808 3616 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p2_1808_2108) (CertRange2.join (CertRange2.leaf c2_9040_p2_2108_2408) (CertRange2.leaf c2_9040_p2_2408_2708))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p2_2708_3008) (CertRange2.leaf c2_9040_p2_3008_3308)) (CertRange2.join (CertRange2.leaf c2_9040_p2_3308_3608) (CertRange2.leaf c2_9040_p2_3608_3616))))

end Collatz.RiseCapsShort.ChainC110
