import Collatz.RiseCapsShort.ChainA086

/-!
# Zero-Mathlib Kernel Certificate `ChainA087` (R2 (14558,14573) part 1/5 (2912 steps))
-/

namespace Collatz.RiseCapsShort.ChainA087

open Collatz.RiseCapsKernel

private theorem c2_14558_p1_0_261 : checkR2Fast28Range 14558 14573 0 261 = true := by decide +kernel
private theorem c2_14558_p1_261_522 : checkR2Fast28Range 14558 14573 261 522 = true := by decide +kernel
private theorem c2_14558_p1_522_783 : checkR2Fast28Range 14558 14573 522 783 = true := by decide +kernel
private theorem c2_14558_p1_783_1044 : checkR2Fast28Range 14558 14573 783 1044 = true := by decide +kernel
private theorem c2_14558_p1_1044_1305 : checkR2Fast28Range 14558 14573 1044 1305 = true := by decide +kernel
private theorem c2_14558_p1_1305_1566 : checkR2Fast28Range 14558 14573 1305 1566 = true := by decide +kernel
private theorem c2_14558_p1_1566_1827 : checkR2Fast28Range 14558 14573 1566 1827 = true := by decide +kernel
private theorem c2_14558_p1_1827_2088 : checkR2Fast28Range 14558 14573 1827 2088 = true := by decide +kernel
private theorem c2_14558_p1_2088_2349 : checkR2Fast28Range 14558 14573 2088 2349 = true := by decide +kernel
private theorem c2_14558_p1_2349_2610 : checkR2Fast28Range 14558 14573 2349 2610 = true := by decide +kernel
private theorem c2_14558_p1_2610_2871 : checkR2Fast28Range 14558 14573 2610 2871 = true := by decide +kernel
private theorem c2_14558_p1_2871_2912 : checkR2Fast28Range 14558 14573 2871 2912 = true := by decide +kernel
theorem cert_r2_14558_p1 : CertRange2 14558 14573 0 2912 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p1_0_261) (CertRange2.join (CertRange2.leaf c2_14558_p1_261_522) (CertRange2.leaf c2_14558_p1_522_783))) (CertRange2.join (CertRange2.leaf c2_14558_p1_783_1044) (CertRange2.join (CertRange2.leaf c2_14558_p1_1044_1305) (CertRange2.leaf c2_14558_p1_1305_1566)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p1_1566_1827) (CertRange2.join (CertRange2.leaf c2_14558_p1_1827_2088) (CertRange2.leaf c2_14558_p1_2088_2349))) (CertRange2.join (CertRange2.leaf c2_14558_p1_2349_2610) (CertRange2.join (CertRange2.leaf c2_14558_p1_2610_2871) (CertRange2.leaf c2_14558_p1_2871_2912)))))

end Collatz.RiseCapsShort.ChainA087
