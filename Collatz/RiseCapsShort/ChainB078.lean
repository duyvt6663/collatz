import Collatz.RiseCapsShort.ChainB077

/-!
# Zero-Mathlib Kernel Certificate `ChainB078` (R2 (17985,18007) part 4/6 (2998 steps))
-/

namespace Collatz.RiseCapsShort.ChainB078

open Collatz.RiseCapsKernel

private theorem c2_17985_p4_8992_9203 : checkR2Fast28Range 17985 18007 8992 9203 = true := by decide +kernel
private theorem c2_17985_p4_9203_9414 : checkR2Fast28Range 17985 18007 9203 9414 = true := by decide +kernel
private theorem c2_17985_p4_9414_9625 : checkR2Fast28Range 17985 18007 9414 9625 = true := by decide +kernel
private theorem c2_17985_p4_9625_9836 : checkR2Fast28Range 17985 18007 9625 9836 = true := by decide +kernel
private theorem c2_17985_p4_9836_10047 : checkR2Fast28Range 17985 18007 9836 10047 = true := by decide +kernel
private theorem c2_17985_p4_10047_10258 : checkR2Fast28Range 17985 18007 10047 10258 = true := by decide +kernel
private theorem c2_17985_p4_10258_10469 : checkR2Fast28Range 17985 18007 10258 10469 = true := by decide +kernel
private theorem c2_17985_p4_10469_10680 : checkR2Fast28Range 17985 18007 10469 10680 = true := by decide +kernel
private theorem c2_17985_p4_10680_10891 : checkR2Fast28Range 17985 18007 10680 10891 = true := by decide +kernel
private theorem c2_17985_p4_10891_11102 : checkR2Fast28Range 17985 18007 10891 11102 = true := by decide +kernel
private theorem c2_17985_p4_11102_11313 : checkR2Fast28Range 17985 18007 11102 11313 = true := by decide +kernel
private theorem c2_17985_p4_11313_11524 : checkR2Fast28Range 17985 18007 11313 11524 = true := by decide +kernel
private theorem c2_17985_p4_11524_11735 : checkR2Fast28Range 17985 18007 11524 11735 = true := by decide +kernel
private theorem c2_17985_p4_11735_11946 : checkR2Fast28Range 17985 18007 11735 11946 = true := by decide +kernel
private theorem c2_17985_p4_11946_11990 : checkR2Fast28Range 17985 18007 11946 11990 = true := by decide +kernel
theorem cert_r2_17985_p4 : CertRange2 17985 18007 8992 11990 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_8992_9203) (CertRange2.join (CertRange2.leaf c2_17985_p4_9203_9414) (CertRange2.leaf c2_17985_p4_9414_9625))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_9625_9836) (CertRange2.leaf c2_17985_p4_9836_10047)) (CertRange2.join (CertRange2.leaf c2_17985_p4_10047_10258) (CertRange2.leaf c2_17985_p4_10258_10469)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_10469_10680) (CertRange2.leaf c2_17985_p4_10680_10891)) (CertRange2.join (CertRange2.leaf c2_17985_p4_10891_11102) (CertRange2.leaf c2_17985_p4_11102_11313))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p4_11313_11524) (CertRange2.leaf c2_17985_p4_11524_11735)) (CertRange2.join (CertRange2.leaf c2_17985_p4_11735_11946) (CertRange2.leaf c2_17985_p4_11946_11990)))))

end Collatz.RiseCapsShort.ChainB078
