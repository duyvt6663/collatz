import Collatz.RiseCapsShort.ChainB102

/-!
# Zero-Mathlib Kernel Certificate `ChainB103` (R2 (24305,24328) part 12/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainB103

open Collatz.RiseCapsKernel

private theorem c2_24305_p12_22280_22436 : checkR2Fast28Range 24305 24328 22280 22436 = true := by decide +kernel
private theorem c2_24305_p12_22436_22592 : checkR2Fast28Range 24305 24328 22436 22592 = true := by decide +kernel
private theorem c2_24305_p12_22592_22748 : checkR2Fast28Range 24305 24328 22592 22748 = true := by decide +kernel
private theorem c2_24305_p12_22748_22904 : checkR2Fast28Range 24305 24328 22748 22904 = true := by decide +kernel
private theorem c2_24305_p12_22904_23060 : checkR2Fast28Range 24305 24328 22904 23060 = true := by decide +kernel
private theorem c2_24305_p12_23060_23216 : checkR2Fast28Range 24305 24328 23060 23216 = true := by decide +kernel
private theorem c2_24305_p12_23216_23372 : checkR2Fast28Range 24305 24328 23216 23372 = true := by decide +kernel
private theorem c2_24305_p12_23372_23528 : checkR2Fast28Range 24305 24328 23372 23528 = true := by decide +kernel
private theorem c2_24305_p12_23528_23684 : checkR2Fast28Range 24305 24328 23528 23684 = true := by decide +kernel
private theorem c2_24305_p12_23684_23840 : checkR2Fast28Range 24305 24328 23684 23840 = true := by decide +kernel
private theorem c2_24305_p12_23840_23996 : checkR2Fast28Range 24305 24328 23840 23996 = true := by decide +kernel
private theorem c2_24305_p12_23996_24152 : checkR2Fast28Range 24305 24328 23996 24152 = true := by decide +kernel
private theorem c2_24305_p12_24152_24305 : checkR2Fast28Range 24305 24328 24152 24305 = true := by decide +kernel
theorem cert_r2_24305_p12 : CertRange2 24305 24328 22280 24305 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p12_22280_22436) (CertRange2.join (CertRange2.leaf c2_24305_p12_22436_22592) (CertRange2.leaf c2_24305_p12_22592_22748))) (CertRange2.join (CertRange2.leaf c2_24305_p12_22748_22904) (CertRange2.join (CertRange2.leaf c2_24305_p12_22904_23060) (CertRange2.leaf c2_24305_p12_23060_23216)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p12_23216_23372) (CertRange2.join (CertRange2.leaf c2_24305_p12_23372_23528) (CertRange2.leaf c2_24305_p12_23528_23684))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p12_23684_23840) (CertRange2.leaf c2_24305_p12_23840_23996)) (CertRange2.join (CertRange2.leaf c2_24305_p12_23996_24152) (CertRange2.leaf c2_24305_p12_24152_24305)))))

end Collatz.RiseCapsShort.ChainB103
