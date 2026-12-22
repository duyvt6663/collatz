import Collatz.RiseCapsShort.ChainB097

/-!
# Zero-Mathlib Kernel Certificate `ChainB098` (R2 (14558,14573) part 5/7 (2080 steps))
-/

namespace Collatz.RiseCapsShort.ChainB098

open Collatz.RiseCapsKernel

private theorem c2_14558_p5_8319_8580 : checkR2Fast28Range 14558 14573 8319 8580 = true := by decide +kernel
private theorem c2_14558_p5_8580_8841 : checkR2Fast28Range 14558 14573 8580 8841 = true := by decide +kernel
private theorem c2_14558_p5_8841_9102 : checkR2Fast28Range 14558 14573 8841 9102 = true := by decide +kernel
private theorem c2_14558_p5_9102_9363 : checkR2Fast28Range 14558 14573 9102 9363 = true := by decide +kernel
private theorem c2_14558_p5_9363_9624 : checkR2Fast28Range 14558 14573 9363 9624 = true := by decide +kernel
private theorem c2_14558_p5_9624_9885 : checkR2Fast28Range 14558 14573 9624 9885 = true := by decide +kernel
private theorem c2_14558_p5_9885_10146 : checkR2Fast28Range 14558 14573 9885 10146 = true := by decide +kernel
private theorem c2_14558_p5_10146_10399 : checkR2Fast28Range 14558 14573 10146 10399 = true := by decide +kernel
theorem cert_r2_14558_p5 : CertRange2 14558 14573 8319 10399 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p5_8319_8580) (CertRange2.leaf c2_14558_p5_8580_8841)) (CertRange2.join (CertRange2.leaf c2_14558_p5_8841_9102) (CertRange2.leaf c2_14558_p5_9102_9363))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p5_9363_9624) (CertRange2.leaf c2_14558_p5_9624_9885)) (CertRange2.join (CertRange2.leaf c2_14558_p5_9885_10146) (CertRange2.leaf c2_14558_p5_10146_10399))))

end Collatz.RiseCapsShort.ChainB098
