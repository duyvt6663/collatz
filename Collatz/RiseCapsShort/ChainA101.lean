import Collatz.RiseCapsShort.ChainA100

/-!
# Zero-Mathlib Kernel Certificate `ChainA101` (R2 (24305,24328) part 11/12 (2026 steps))
-/

namespace Collatz.RiseCapsShort.ChainA101

open Collatz.RiseCapsKernel

private theorem c2_24305_p11_20254_20410 : checkR2Fast28Range 24305 24328 20254 20410 = true := by decide +kernel
private theorem c2_24305_p11_20410_20566 : checkR2Fast28Range 24305 24328 20410 20566 = true := by decide +kernel
private theorem c2_24305_p11_20566_20722 : checkR2Fast28Range 24305 24328 20566 20722 = true := by decide +kernel
private theorem c2_24305_p11_20722_20878 : checkR2Fast28Range 24305 24328 20722 20878 = true := by decide +kernel
private theorem c2_24305_p11_20878_21034 : checkR2Fast28Range 24305 24328 20878 21034 = true := by decide +kernel
private theorem c2_24305_p11_21034_21190 : checkR2Fast28Range 24305 24328 21034 21190 = true := by decide +kernel
private theorem c2_24305_p11_21190_21346 : checkR2Fast28Range 24305 24328 21190 21346 = true := by decide +kernel
private theorem c2_24305_p11_21346_21502 : checkR2Fast28Range 24305 24328 21346 21502 = true := by decide +kernel
private theorem c2_24305_p11_21502_21658 : checkR2Fast28Range 24305 24328 21502 21658 = true := by decide +kernel
private theorem c2_24305_p11_21658_21814 : checkR2Fast28Range 24305 24328 21658 21814 = true := by decide +kernel
private theorem c2_24305_p11_21814_21970 : checkR2Fast28Range 24305 24328 21814 21970 = true := by decide +kernel
private theorem c2_24305_p11_21970_22126 : checkR2Fast28Range 24305 24328 21970 22126 = true := by decide +kernel
private theorem c2_24305_p11_22126_22280 : checkR2Fast28Range 24305 24328 22126 22280 = true := by decide +kernel
theorem cert_r2_24305_p11 : CertRange2 24305 24328 20254 22280 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p11_20254_20410) (CertRange2.join (CertRange2.leaf c2_24305_p11_20410_20566) (CertRange2.leaf c2_24305_p11_20566_20722))) (CertRange2.join (CertRange2.leaf c2_24305_p11_20722_20878) (CertRange2.join (CertRange2.leaf c2_24305_p11_20878_21034) (CertRange2.leaf c2_24305_p11_21034_21190)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p11_21190_21346) (CertRange2.join (CertRange2.leaf c2_24305_p11_21346_21502) (CertRange2.leaf c2_24305_p11_21502_21658))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p11_21658_21814) (CertRange2.leaf c2_24305_p11_21814_21970)) (CertRange2.join (CertRange2.leaf c2_24305_p11_21970_22126) (CertRange2.leaf c2_24305_p11_22126_22280)))))

end Collatz.RiseCapsShort.ChainA101
