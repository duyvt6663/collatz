import Collatz.RiseCapsShort.ChainA099

/-!
# Zero-Mathlib Kernel Certificate `ChainA100` (R2 (24305,24328) part 4/12 (2026 steps))
-/

namespace Collatz.RiseCapsShort.ChainA100

open Collatz.RiseCapsKernel

private theorem c2_24305_p4_6076_6232 : checkR2Fast28Range 24305 24328 6076 6232 = true := by decide +kernel
private theorem c2_24305_p4_6232_6388 : checkR2Fast28Range 24305 24328 6232 6388 = true := by decide +kernel
private theorem c2_24305_p4_6388_6544 : checkR2Fast28Range 24305 24328 6388 6544 = true := by decide +kernel
private theorem c2_24305_p4_6544_6700 : checkR2Fast28Range 24305 24328 6544 6700 = true := by decide +kernel
private theorem c2_24305_p4_6700_6856 : checkR2Fast28Range 24305 24328 6700 6856 = true := by decide +kernel
private theorem c2_24305_p4_6856_7012 : checkR2Fast28Range 24305 24328 6856 7012 = true := by decide +kernel
private theorem c2_24305_p4_7012_7168 : checkR2Fast28Range 24305 24328 7012 7168 = true := by decide +kernel
private theorem c2_24305_p4_7168_7324 : checkR2Fast28Range 24305 24328 7168 7324 = true := by decide +kernel
private theorem c2_24305_p4_7324_7480 : checkR2Fast28Range 24305 24328 7324 7480 = true := by decide +kernel
private theorem c2_24305_p4_7480_7636 : checkR2Fast28Range 24305 24328 7480 7636 = true := by decide +kernel
private theorem c2_24305_p4_7636_7792 : checkR2Fast28Range 24305 24328 7636 7792 = true := by decide +kernel
private theorem c2_24305_p4_7792_7948 : checkR2Fast28Range 24305 24328 7792 7948 = true := by decide +kernel
private theorem c2_24305_p4_7948_8102 : checkR2Fast28Range 24305 24328 7948 8102 = true := by decide +kernel
theorem cert_r2_24305_p4 : CertRange2 24305 24328 6076 8102 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_6076_6232) (CertRange2.join (CertRange2.leaf c2_24305_p4_6232_6388) (CertRange2.leaf c2_24305_p4_6388_6544))) (CertRange2.join (CertRange2.leaf c2_24305_p4_6544_6700) (CertRange2.join (CertRange2.leaf c2_24305_p4_6700_6856) (CertRange2.leaf c2_24305_p4_6856_7012)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_7012_7168) (CertRange2.join (CertRange2.leaf c2_24305_p4_7168_7324) (CertRange2.leaf c2_24305_p4_7324_7480))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_7480_7636) (CertRange2.leaf c2_24305_p4_7636_7792)) (CertRange2.join (CertRange2.leaf c2_24305_p4_7792_7948) (CertRange2.leaf c2_24305_p4_7948_8102)))))

end Collatz.RiseCapsShort.ChainA100
