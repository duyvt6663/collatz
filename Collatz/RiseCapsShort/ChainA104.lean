import Collatz.RiseCapsShort.ChainA103

/-!
# Zero-Mathlib Kernel Certificate `ChainA104` (R2 (17985,18007) part 5/9 (1999 steps))
-/

namespace Collatz.RiseCapsShort.ChainA104

open Collatz.RiseCapsKernel

private theorem c2_17985_p5_7993_8204 : checkR2Fast28Range 17985 18007 7993 8204 = true := by decide +kernel
private theorem c2_17985_p5_8204_8415 : checkR2Fast28Range 17985 18007 8204 8415 = true := by decide +kernel
private theorem c2_17985_p5_8415_8626 : checkR2Fast28Range 17985 18007 8415 8626 = true := by decide +kernel
private theorem c2_17985_p5_8626_8837 : checkR2Fast28Range 17985 18007 8626 8837 = true := by decide +kernel
private theorem c2_17985_p5_8837_9048 : checkR2Fast28Range 17985 18007 8837 9048 = true := by decide +kernel
private theorem c2_17985_p5_9048_9259 : checkR2Fast28Range 17985 18007 9048 9259 = true := by decide +kernel
private theorem c2_17985_p5_9259_9470 : checkR2Fast28Range 17985 18007 9259 9470 = true := by decide +kernel
private theorem c2_17985_p5_9470_9681 : checkR2Fast28Range 17985 18007 9470 9681 = true := by decide +kernel
private theorem c2_17985_p5_9681_9892 : checkR2Fast28Range 17985 18007 9681 9892 = true := by decide +kernel
private theorem c2_17985_p5_9892_9992 : checkR2Fast28Range 17985 18007 9892 9992 = true := by decide +kernel
theorem cert_r2_17985_p5 : CertRange2 17985 18007 7993 9992 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_7993_8204) (CertRange2.leaf c2_17985_p5_8204_8415)) (CertRange2.join (CertRange2.leaf c2_17985_p5_8415_8626) (CertRange2.join (CertRange2.leaf c2_17985_p5_8626_8837) (CertRange2.leaf c2_17985_p5_8837_9048)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_9048_9259) (CertRange2.leaf c2_17985_p5_9259_9470)) (CertRange2.join (CertRange2.leaf c2_17985_p5_9470_9681) (CertRange2.join (CertRange2.leaf c2_17985_p5_9681_9892) (CertRange2.leaf c2_17985_p5_9892_9992)))))

end Collatz.RiseCapsShort.ChainA104
