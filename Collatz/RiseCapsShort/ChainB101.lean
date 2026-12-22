import Collatz.RiseCapsShort.ChainB100

/-!
# Zero-Mathlib Kernel Certificate `ChainB101` (R2 (24305,24328) part 1/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainB101

open Collatz.RiseCapsKernel

private theorem c2_24305_p1_0_156 : checkR2Fast28Range 24305 24328 0 156 = true := by decide +kernel
private theorem c2_24305_p1_156_312 : checkR2Fast28Range 24305 24328 156 312 = true := by decide +kernel
private theorem c2_24305_p1_312_468 : checkR2Fast28Range 24305 24328 312 468 = true := by decide +kernel
private theorem c2_24305_p1_468_624 : checkR2Fast28Range 24305 24328 468 624 = true := by decide +kernel
private theorem c2_24305_p1_624_780 : checkR2Fast28Range 24305 24328 624 780 = true := by decide +kernel
private theorem c2_24305_p1_780_936 : checkR2Fast28Range 24305 24328 780 936 = true := by decide +kernel
private theorem c2_24305_p1_936_1092 : checkR2Fast28Range 24305 24328 936 1092 = true := by decide +kernel
private theorem c2_24305_p1_1092_1248 : checkR2Fast28Range 24305 24328 1092 1248 = true := by decide +kernel
private theorem c2_24305_p1_1248_1404 : checkR2Fast28Range 24305 24328 1248 1404 = true := by decide +kernel
private theorem c2_24305_p1_1404_1560 : checkR2Fast28Range 24305 24328 1404 1560 = true := by decide +kernel
private theorem c2_24305_p1_1560_1716 : checkR2Fast28Range 24305 24328 1560 1716 = true := by decide +kernel
private theorem c2_24305_p1_1716_1872 : checkR2Fast28Range 24305 24328 1716 1872 = true := by decide +kernel
private theorem c2_24305_p1_1872_2025 : checkR2Fast28Range 24305 24328 1872 2025 = true := by decide +kernel
theorem cert_r2_24305_p1 : CertRange2 24305 24328 0 2025 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p1_0_156) (CertRange2.join (CertRange2.leaf c2_24305_p1_156_312) (CertRange2.leaf c2_24305_p1_312_468))) (CertRange2.join (CertRange2.leaf c2_24305_p1_468_624) (CertRange2.join (CertRange2.leaf c2_24305_p1_624_780) (CertRange2.leaf c2_24305_p1_780_936)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p1_936_1092) (CertRange2.join (CertRange2.leaf c2_24305_p1_1092_1248) (CertRange2.leaf c2_24305_p1_1248_1404))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p1_1404_1560) (CertRange2.leaf c2_24305_p1_1560_1716)) (CertRange2.join (CertRange2.leaf c2_24305_p1_1716_1872) (CertRange2.leaf c2_24305_p1_1872_2025)))))

end Collatz.RiseCapsShort.ChainB101
