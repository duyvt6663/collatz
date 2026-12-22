import Collatz.RiseCapsShort.ChainA078

/-!
# Zero-Mathlib Kernel Certificate `ChainA079` (R2 (17985,18007) part 5/6 (2998 steps))
-/

namespace Collatz.RiseCapsShort.ChainA079

open Collatz.RiseCapsKernel

private theorem c2_17985_p5_11990_12201 : checkR2Fast28Range 17985 18007 11990 12201 = true := by decide +kernel
private theorem c2_17985_p5_12201_12412 : checkR2Fast28Range 17985 18007 12201 12412 = true := by decide +kernel
private theorem c2_17985_p5_12412_12623 : checkR2Fast28Range 17985 18007 12412 12623 = true := by decide +kernel
private theorem c2_17985_p5_12623_12834 : checkR2Fast28Range 17985 18007 12623 12834 = true := by decide +kernel
private theorem c2_17985_p5_12834_13045 : checkR2Fast28Range 17985 18007 12834 13045 = true := by decide +kernel
private theorem c2_17985_p5_13045_13256 : checkR2Fast28Range 17985 18007 13045 13256 = true := by decide +kernel
private theorem c2_17985_p5_13256_13467 : checkR2Fast28Range 17985 18007 13256 13467 = true := by decide +kernel
private theorem c2_17985_p5_13467_13678 : checkR2Fast28Range 17985 18007 13467 13678 = true := by decide +kernel
private theorem c2_17985_p5_13678_13889 : checkR2Fast28Range 17985 18007 13678 13889 = true := by decide +kernel
private theorem c2_17985_p5_13889_14100 : checkR2Fast28Range 17985 18007 13889 14100 = true := by decide +kernel
private theorem c2_17985_p5_14100_14311 : checkR2Fast28Range 17985 18007 14100 14311 = true := by decide +kernel
private theorem c2_17985_p5_14311_14522 : checkR2Fast28Range 17985 18007 14311 14522 = true := by decide +kernel
private theorem c2_17985_p5_14522_14733 : checkR2Fast28Range 17985 18007 14522 14733 = true := by decide +kernel
private theorem c2_17985_p5_14733_14944 : checkR2Fast28Range 17985 18007 14733 14944 = true := by decide +kernel
private theorem c2_17985_p5_14944_14988 : checkR2Fast28Range 17985 18007 14944 14988 = true := by decide +kernel
theorem cert_r2_17985_p5 : CertRange2 17985 18007 11990 14988 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_11990_12201) (CertRange2.join (CertRange2.leaf c2_17985_p5_12201_12412) (CertRange2.leaf c2_17985_p5_12412_12623))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_12623_12834) (CertRange2.leaf c2_17985_p5_12834_13045)) (CertRange2.join (CertRange2.leaf c2_17985_p5_13045_13256) (CertRange2.leaf c2_17985_p5_13256_13467)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_13467_13678) (CertRange2.leaf c2_17985_p5_13678_13889)) (CertRange2.join (CertRange2.leaf c2_17985_p5_13889_14100) (CertRange2.leaf c2_17985_p5_14100_14311))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p5_14311_14522) (CertRange2.leaf c2_17985_p5_14522_14733)) (CertRange2.join (CertRange2.leaf c2_17985_p5_14733_14944) (CertRange2.leaf c2_17985_p5_14944_14988)))))

end Collatz.RiseCapsShort.ChainA079
