import Collatz.RiseCapsShort.ChainB105

/-!
# Zero-Mathlib Kernel Certificate `ChainB106` (R2 (17985,18007) part 9/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainB106

open Collatz.RiseCapsKernel

private theorem c2_17985_p9_15987_16198 : checkR2Fast28Range 17985 18007 15987 16198 = true := by decide +kernel
private theorem c2_17985_p9_16198_16409 : checkR2Fast28Range 17985 18007 16198 16409 = true := by decide +kernel
private theorem c2_17985_p9_16409_16620 : checkR2Fast28Range 17985 18007 16409 16620 = true := by decide +kernel
private theorem c2_17985_p9_16620_16831 : checkR2Fast28Range 17985 18007 16620 16831 = true := by decide +kernel
private theorem c2_17985_p9_16831_17042 : checkR2Fast28Range 17985 18007 16831 17042 = true := by decide +kernel
private theorem c2_17985_p9_17042_17253 : checkR2Fast28Range 17985 18007 17042 17253 = true := by decide +kernel
private theorem c2_17985_p9_17253_17464 : checkR2Fast28Range 17985 18007 17253 17464 = true := by decide +kernel
private theorem c2_17985_p9_17464_17675 : checkR2Fast28Range 17985 18007 17464 17675 = true := by decide +kernel
private theorem c2_17985_p9_17675_17886 : checkR2Fast28Range 17985 18007 17675 17886 = true := by decide +kernel
private theorem c2_17985_p9_17886_17985 : checkR2Fast28Range 17985 18007 17886 17985 = true := by decide +kernel
theorem cert_r2_17985_p9 : CertRange2 17985 18007 15987 17985 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p9_15987_16198) (CertRange2.leaf c2_17985_p9_16198_16409)) (CertRange2.join (CertRange2.leaf c2_17985_p9_16409_16620) (CertRange2.join (CertRange2.leaf c2_17985_p9_16620_16831) (CertRange2.leaf c2_17985_p9_16831_17042)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p9_17042_17253) (CertRange2.leaf c2_17985_p9_17253_17464)) (CertRange2.join (CertRange2.leaf c2_17985_p9_17464_17675) (CertRange2.join (CertRange2.leaf c2_17985_p9_17675_17886) (CertRange2.leaf c2_17985_p9_17886_17985)))))

end Collatz.RiseCapsShort.ChainB106
