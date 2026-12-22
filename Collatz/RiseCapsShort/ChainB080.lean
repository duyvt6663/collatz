import Collatz.RiseCapsShort.ChainB079

/-!
# Zero-Mathlib Kernel Certificate `ChainB080` (R2 (17985,18007) part 6/6 (2997 steps))
-/

namespace Collatz.RiseCapsShort.ChainB080

open Collatz.RiseCapsKernel

private theorem c2_17985_p6_14988_15199 : checkR2Fast28Range 17985 18007 14988 15199 = true := by decide +kernel
private theorem c2_17985_p6_15199_15410 : checkR2Fast28Range 17985 18007 15199 15410 = true := by decide +kernel
private theorem c2_17985_p6_15410_15621 : checkR2Fast28Range 17985 18007 15410 15621 = true := by decide +kernel
private theorem c2_17985_p6_15621_15832 : checkR2Fast28Range 17985 18007 15621 15832 = true := by decide +kernel
private theorem c2_17985_p6_15832_16043 : checkR2Fast28Range 17985 18007 15832 16043 = true := by decide +kernel
private theorem c2_17985_p6_16043_16254 : checkR2Fast28Range 17985 18007 16043 16254 = true := by decide +kernel
private theorem c2_17985_p6_16254_16465 : checkR2Fast28Range 17985 18007 16254 16465 = true := by decide +kernel
private theorem c2_17985_p6_16465_16676 : checkR2Fast28Range 17985 18007 16465 16676 = true := by decide +kernel
private theorem c2_17985_p6_16676_16887 : checkR2Fast28Range 17985 18007 16676 16887 = true := by decide +kernel
private theorem c2_17985_p6_16887_17098 : checkR2Fast28Range 17985 18007 16887 17098 = true := by decide +kernel
private theorem c2_17985_p6_17098_17309 : checkR2Fast28Range 17985 18007 17098 17309 = true := by decide +kernel
private theorem c2_17985_p6_17309_17520 : checkR2Fast28Range 17985 18007 17309 17520 = true := by decide +kernel
private theorem c2_17985_p6_17520_17731 : checkR2Fast28Range 17985 18007 17520 17731 = true := by decide +kernel
private theorem c2_17985_p6_17731_17942 : checkR2Fast28Range 17985 18007 17731 17942 = true := by decide +kernel
private theorem c2_17985_p6_17942_17985 : checkR2Fast28Range 17985 18007 17942 17985 = true := by decide +kernel
theorem cert_r2_17985_p6 : CertRange2 17985 18007 14988 17985 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_14988_15199) (CertRange2.join (CertRange2.leaf c2_17985_p6_15199_15410) (CertRange2.leaf c2_17985_p6_15410_15621))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_15621_15832) (CertRange2.leaf c2_17985_p6_15832_16043)) (CertRange2.join (CertRange2.leaf c2_17985_p6_16043_16254) (CertRange2.leaf c2_17985_p6_16254_16465)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_16465_16676) (CertRange2.leaf c2_17985_p6_16676_16887)) (CertRange2.join (CertRange2.leaf c2_17985_p6_16887_17098) (CertRange2.leaf c2_17985_p6_17098_17309))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p6_17309_17520) (CertRange2.leaf c2_17985_p6_17520_17731)) (CertRange2.join (CertRange2.leaf c2_17985_p6_17731_17942) (CertRange2.leaf c2_17985_p6_17942_17985)))))

end Collatz.RiseCapsShort.ChainB080
