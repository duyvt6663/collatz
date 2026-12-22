import Collatz.RiseCapsShort.ChainB104

/-!
# Zero-Mathlib Kernel Certificate `ChainB105` (R2 (17985,18007) part 4/9 (1998 steps))
-/

namespace Collatz.RiseCapsShort.ChainB105

open Collatz.RiseCapsKernel

private theorem c2_17985_p4_5995_6206 : checkR2Fast28Range 17985 18007 5995 6206 = true := by decide +kernel
private theorem c2_17985_p4_6206_6417 : checkR2Fast28Range 17985 18007 6206 6417 = true := by decide +kernel
private theorem c2_17985_p4_6417_6628 : checkR2Fast28Range 17985 18007 6417 6628 = true := by decide +kernel
private theorem c2_17985_p4_6628_6839 : checkR2Fast28Range 17985 18007 6628 6839 = true := by decide +kernel
private theorem c2_17985_p4_6839_7050 : checkR2Fast28Range 17985 18007 6839 7050 = true := by decide +kernel
private theorem c2_17985_p4_7050_7261 : checkR2Fast28Range 17985 18007 7050 7261 = true := by decide +kernel
private theorem c2_17985_p4_7261_7472 : checkR2Fast28Range 17985 18007 7261 7472 = true := by decide +kernel
private theorem c2_17985_p4_7472_7683 : checkR2Fast28Range 17985 18007 7472 7683 = true := by decide +kernel
private theorem c2_17985_p4_7683_7894 : checkR2Fast28Range 17985 18007 7683 7894 = true := by decide +kernel
private theorem c2_17985_p4_7894_7993 : checkR2Fast28Range 17985 18007 7894 7993 = true := by decide +kernel
theorem cert_r2_17985_p4 : CertRange2 17985 18007 5995 7993 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_5995_6206) (CertRange2.leaf c2_17985_p4_6206_6417)) (CertRange2.join (CertRange2.leaf c2_17985_p4_6417_6628) (CertRange2.join (CertRange2.leaf c2_17985_p4_6628_6839) (CertRange2.leaf c2_17985_p4_6839_7050)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_7050_7261) (CertRange2.leaf c2_17985_p4_7261_7472)) (CertRange2.join (CertRange2.leaf c2_17985_p4_7472_7683) (CertRange2.join (CertRange2.leaf c2_17985_p4_7683_7894) (CertRange2.leaf c2_17985_p4_7894_7993)))))

end Collatz.RiseCapsShort.ChainB105
