import Collatz.RiseCapsShort.ChainB112

/-!
# Zero-Mathlib Kernel Certificate `ChainB113` (R2 (6978,6997) part 4/4 (1744 steps))
-/

namespace Collatz.RiseCapsShort.ChainB113

open Collatz.RiseCapsKernel

private theorem c2_6978_p4_5234_5534 : checkR2Fast28Range 6978 6997 5234 5534 = true := by decide +kernel
private theorem c2_6978_p4_5534_5834 : checkR2Fast28Range 6978 6997 5534 5834 = true := by decide +kernel
private theorem c2_6978_p4_5834_6134 : checkR2Fast28Range 6978 6997 5834 6134 = true := by decide +kernel
private theorem c2_6978_p4_6134_6434 : checkR2Fast28Range 6978 6997 6134 6434 = true := by decide +kernel
private theorem c2_6978_p4_6434_6734 : checkR2Fast28Range 6978 6997 6434 6734 = true := by decide +kernel
private theorem c2_6978_p4_6734_6978 : checkR2Fast28Range 6978 6997 6734 6978 = true := by decide +kernel
theorem cert_r2_6978_p4 : CertRange2 6978 6997 5234 6978 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p4_5234_5534) (CertRange2.join (CertRange2.leaf c2_6978_p4_5534_5834) (CertRange2.leaf c2_6978_p4_5834_6134))) (CertRange2.join (CertRange2.leaf c2_6978_p4_6134_6434) (CertRange2.join (CertRange2.leaf c2_6978_p4_6434_6734) (CertRange2.leaf c2_6978_p4_6734_6978))))

end Collatz.RiseCapsShort.ChainB113
