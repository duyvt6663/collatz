import Collatz.RiseCapsShort.ChainA101

/-!
# Zero-Mathlib Kernel Certificate `ChainA102` (R2 (24305,24328) part 5/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainA102

open Collatz.RiseCapsKernel

private theorem c2_24305_p5_8102_8258 : checkR2Fast28Range 24305 24328 8102 8258 = true := by decide +kernel
private theorem c2_24305_p5_8258_8414 : checkR2Fast28Range 24305 24328 8258 8414 = true := by decide +kernel
private theorem c2_24305_p5_8414_8570 : checkR2Fast28Range 24305 24328 8414 8570 = true := by decide +kernel
private theorem c2_24305_p5_8570_8726 : checkR2Fast28Range 24305 24328 8570 8726 = true := by decide +kernel
private theorem c2_24305_p5_8726_8882 : checkR2Fast28Range 24305 24328 8726 8882 = true := by decide +kernel
private theorem c2_24305_p5_8882_9038 : checkR2Fast28Range 24305 24328 8882 9038 = true := by decide +kernel
private theorem c2_24305_p5_9038_9194 : checkR2Fast28Range 24305 24328 9038 9194 = true := by decide +kernel
private theorem c2_24305_p5_9194_9350 : checkR2Fast28Range 24305 24328 9194 9350 = true := by decide +kernel
private theorem c2_24305_p5_9350_9506 : checkR2Fast28Range 24305 24328 9350 9506 = true := by decide +kernel
private theorem c2_24305_p5_9506_9662 : checkR2Fast28Range 24305 24328 9506 9662 = true := by decide +kernel
private theorem c2_24305_p5_9662_9818 : checkR2Fast28Range 24305 24328 9662 9818 = true := by decide +kernel
private theorem c2_24305_p5_9818_9974 : checkR2Fast28Range 24305 24328 9818 9974 = true := by decide +kernel
private theorem c2_24305_p5_9974_10127 : checkR2Fast28Range 24305 24328 9974 10127 = true := by decide +kernel
theorem cert_r2_24305_p5 : CertRange2 24305 24328 8102 10127 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_8102_8258) (CertRange2.join (CertRange2.leaf c2_24305_p5_8258_8414) (CertRange2.leaf c2_24305_p5_8414_8570))) (CertRange2.join (CertRange2.leaf c2_24305_p5_8570_8726) (CertRange2.join (CertRange2.leaf c2_24305_p5_8726_8882) (CertRange2.leaf c2_24305_p5_8882_9038)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_9038_9194) (CertRange2.join (CertRange2.leaf c2_24305_p5_9194_9350) (CertRange2.leaf c2_24305_p5_9350_9506))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_9506_9662) (CertRange2.leaf c2_24305_p5_9662_9818)) (CertRange2.join (CertRange2.leaf c2_24305_p5_9818_9974) (CertRange2.leaf c2_24305_p5_9974_10127)))))

end Collatz.RiseCapsShort.ChainA102
