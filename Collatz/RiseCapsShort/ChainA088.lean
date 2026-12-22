import Collatz.RiseCapsShort.ChainA087

/-!
# Zero-Mathlib Kernel Certificate `ChainA088` (R2 (14558,14573) part 5/5 (2912 steps))
-/

namespace Collatz.RiseCapsShort.ChainA088

open Collatz.RiseCapsKernel

private theorem c2_14558_p5_11646_11907 : checkR2Fast28Range 14558 14573 11646 11907 = true := by decide +kernel
private theorem c2_14558_p5_11907_12168 : checkR2Fast28Range 14558 14573 11907 12168 = true := by decide +kernel
private theorem c2_14558_p5_12168_12429 : checkR2Fast28Range 14558 14573 12168 12429 = true := by decide +kernel
private theorem c2_14558_p5_12429_12690 : checkR2Fast28Range 14558 14573 12429 12690 = true := by decide +kernel
private theorem c2_14558_p5_12690_12951 : checkR2Fast28Range 14558 14573 12690 12951 = true := by decide +kernel
private theorem c2_14558_p5_12951_13212 : checkR2Fast28Range 14558 14573 12951 13212 = true := by decide +kernel
private theorem c2_14558_p5_13212_13473 : checkR2Fast28Range 14558 14573 13212 13473 = true := by decide +kernel
private theorem c2_14558_p5_13473_13734 : checkR2Fast28Range 14558 14573 13473 13734 = true := by decide +kernel
private theorem c2_14558_p5_13734_13995 : checkR2Fast28Range 14558 14573 13734 13995 = true := by decide +kernel
private theorem c2_14558_p5_13995_14256 : checkR2Fast28Range 14558 14573 13995 14256 = true := by decide +kernel
private theorem c2_14558_p5_14256_14517 : checkR2Fast28Range 14558 14573 14256 14517 = true := by decide +kernel
private theorem c2_14558_p5_14517_14558 : checkR2Fast28Range 14558 14573 14517 14558 = true := by decide +kernel
theorem cert_r2_14558_p5 : CertRange2 14558 14573 11646 14558 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p5_11646_11907) (CertRange2.join (CertRange2.leaf c2_14558_p5_11907_12168) (CertRange2.leaf c2_14558_p5_12168_12429))) (CertRange2.join (CertRange2.leaf c2_14558_p5_12429_12690) (CertRange2.join (CertRange2.leaf c2_14558_p5_12690_12951) (CertRange2.leaf c2_14558_p5_12951_13212)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p5_13212_13473) (CertRange2.join (CertRange2.leaf c2_14558_p5_13473_13734) (CertRange2.leaf c2_14558_p5_13734_13995))) (CertRange2.join (CertRange2.leaf c2_14558_p5_13995_14256) (CertRange2.join (CertRange2.leaf c2_14558_p5_14256_14517) (CertRange2.leaf c2_14558_p5_14517_14558)))))

end Collatz.RiseCapsShort.ChainA088
