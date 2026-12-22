import Collatz.RiseCapsShort.ChainA079

/-!
# Zero-Mathlib Kernel Certificate `ChainA080` (R2 (17985,18007) part 3/6 (2997 steps))
-/

namespace Collatz.RiseCapsShort.ChainA080

open Collatz.RiseCapsKernel

private theorem c2_17985_p3_5995_6206 : checkR2Fast28Range 17985 18007 5995 6206 = true := by decide +kernel
private theorem c2_17985_p3_6206_6417 : checkR2Fast28Range 17985 18007 6206 6417 = true := by decide +kernel
private theorem c2_17985_p3_6417_6628 : checkR2Fast28Range 17985 18007 6417 6628 = true := by decide +kernel
private theorem c2_17985_p3_6628_6839 : checkR2Fast28Range 17985 18007 6628 6839 = true := by decide +kernel
private theorem c2_17985_p3_6839_7050 : checkR2Fast28Range 17985 18007 6839 7050 = true := by decide +kernel
private theorem c2_17985_p3_7050_7261 : checkR2Fast28Range 17985 18007 7050 7261 = true := by decide +kernel
private theorem c2_17985_p3_7261_7472 : checkR2Fast28Range 17985 18007 7261 7472 = true := by decide +kernel
private theorem c2_17985_p3_7472_7683 : checkR2Fast28Range 17985 18007 7472 7683 = true := by decide +kernel
private theorem c2_17985_p3_7683_7894 : checkR2Fast28Range 17985 18007 7683 7894 = true := by decide +kernel
private theorem c2_17985_p3_7894_8105 : checkR2Fast28Range 17985 18007 7894 8105 = true := by decide +kernel
private theorem c2_17985_p3_8105_8316 : checkR2Fast28Range 17985 18007 8105 8316 = true := by decide +kernel
private theorem c2_17985_p3_8316_8527 : checkR2Fast28Range 17985 18007 8316 8527 = true := by decide +kernel
private theorem c2_17985_p3_8527_8738 : checkR2Fast28Range 17985 18007 8527 8738 = true := by decide +kernel
private theorem c2_17985_p3_8738_8949 : checkR2Fast28Range 17985 18007 8738 8949 = true := by decide +kernel
private theorem c2_17985_p3_8949_8992 : checkR2Fast28Range 17985 18007 8949 8992 = true := by decide +kernel
theorem cert_r2_17985_p3 : CertRange2 17985 18007 5995 8992 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_5995_6206) (CertRange2.join (CertRange2.leaf c2_17985_p3_6206_6417) (CertRange2.leaf c2_17985_p3_6417_6628))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_6628_6839) (CertRange2.leaf c2_17985_p3_6839_7050)) (CertRange2.join (CertRange2.leaf c2_17985_p3_7050_7261) (CertRange2.leaf c2_17985_p3_7261_7472)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_7472_7683) (CertRange2.leaf c2_17985_p3_7683_7894)) (CertRange2.join (CertRange2.leaf c2_17985_p3_7894_8105) (CertRange2.leaf c2_17985_p3_8105_8316))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p3_8316_8527) (CertRange2.leaf c2_17985_p3_8527_8738)) (CertRange2.join (CertRange2.leaf c2_17985_p3_8738_8949) (CertRange2.leaf c2_17985_p3_8949_8992)))))

end Collatz.RiseCapsShort.ChainA080
