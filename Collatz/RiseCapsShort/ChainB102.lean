import Collatz.RiseCapsShort.ChainB101

/-!
# Zero-Mathlib Kernel Certificate `ChainB102` (R2 (24305,24328) part 6/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainB102

open Collatz.RiseCapsKernel

private theorem c2_24305_p6_10127_10283 : checkR2Fast28Range 24305 24328 10127 10283 = true := by decide +kernel
private theorem c2_24305_p6_10283_10439 : checkR2Fast28Range 24305 24328 10283 10439 = true := by decide +kernel
private theorem c2_24305_p6_10439_10595 : checkR2Fast28Range 24305 24328 10439 10595 = true := by decide +kernel
private theorem c2_24305_p6_10595_10751 : checkR2Fast28Range 24305 24328 10595 10751 = true := by decide +kernel
private theorem c2_24305_p6_10751_10907 : checkR2Fast28Range 24305 24328 10751 10907 = true := by decide +kernel
private theorem c2_24305_p6_10907_11063 : checkR2Fast28Range 24305 24328 10907 11063 = true := by decide +kernel
private theorem c2_24305_p6_11063_11219 : checkR2Fast28Range 24305 24328 11063 11219 = true := by decide +kernel
private theorem c2_24305_p6_11219_11375 : checkR2Fast28Range 24305 24328 11219 11375 = true := by decide +kernel
private theorem c2_24305_p6_11375_11531 : checkR2Fast28Range 24305 24328 11375 11531 = true := by decide +kernel
private theorem c2_24305_p6_11531_11687 : checkR2Fast28Range 24305 24328 11531 11687 = true := by decide +kernel
private theorem c2_24305_p6_11687_11843 : checkR2Fast28Range 24305 24328 11687 11843 = true := by decide +kernel
private theorem c2_24305_p6_11843_11999 : checkR2Fast28Range 24305 24328 11843 11999 = true := by decide +kernel
private theorem c2_24305_p6_11999_12152 : checkR2Fast28Range 24305 24328 11999 12152 = true := by decide +kernel
theorem cert_r2_24305_p6 : CertRange2 24305 24328 10127 12152 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_10127_10283) (CertRange2.join (CertRange2.leaf c2_24305_p6_10283_10439) (CertRange2.leaf c2_24305_p6_10439_10595))) (CertRange2.join (CertRange2.leaf c2_24305_p6_10595_10751) (CertRange2.join (CertRange2.leaf c2_24305_p6_10751_10907) (CertRange2.leaf c2_24305_p6_10907_11063)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_11063_11219) (CertRange2.join (CertRange2.leaf c2_24305_p6_11219_11375) (CertRange2.leaf c2_24305_p6_11375_11531))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p6_11531_11687) (CertRange2.leaf c2_24305_p6_11687_11843)) (CertRange2.join (CertRange2.leaf c2_24305_p6_11843_11999) (CertRange2.leaf c2_24305_p6_11999_12152)))))

end Collatz.RiseCapsShort.ChainB102
