import Collatz.RiseCapsShort.ChainC098

/-!
# Zero-Mathlib Kernel Certificate `ChainC099` (R2 (24305,24328) part 2/12 (2026 steps))
-/

namespace Collatz.RiseCapsShort.ChainC099

open Collatz.RiseCapsKernel

private theorem c2_24305_p2_2025_2181 : checkR2Fast28Range 24305 24328 2025 2181 = true := by decide +kernel
private theorem c2_24305_p2_2181_2337 : checkR2Fast28Range 24305 24328 2181 2337 = true := by decide +kernel
private theorem c2_24305_p2_2337_2493 : checkR2Fast28Range 24305 24328 2337 2493 = true := by decide +kernel
private theorem c2_24305_p2_2493_2649 : checkR2Fast28Range 24305 24328 2493 2649 = true := by decide +kernel
private theorem c2_24305_p2_2649_2805 : checkR2Fast28Range 24305 24328 2649 2805 = true := by decide +kernel
private theorem c2_24305_p2_2805_2961 : checkR2Fast28Range 24305 24328 2805 2961 = true := by decide +kernel
private theorem c2_24305_p2_2961_3117 : checkR2Fast28Range 24305 24328 2961 3117 = true := by decide +kernel
private theorem c2_24305_p2_3117_3273 : checkR2Fast28Range 24305 24328 3117 3273 = true := by decide +kernel
private theorem c2_24305_p2_3273_3429 : checkR2Fast28Range 24305 24328 3273 3429 = true := by decide +kernel
private theorem c2_24305_p2_3429_3585 : checkR2Fast28Range 24305 24328 3429 3585 = true := by decide +kernel
private theorem c2_24305_p2_3585_3741 : checkR2Fast28Range 24305 24328 3585 3741 = true := by decide +kernel
private theorem c2_24305_p2_3741_3897 : checkR2Fast28Range 24305 24328 3741 3897 = true := by decide +kernel
private theorem c2_24305_p2_3897_4051 : checkR2Fast28Range 24305 24328 3897 4051 = true := by decide +kernel
theorem cert_r2_24305_p2 : CertRange2 24305 24328 2025 4051 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_2025_2181) (CertRange2.join (CertRange2.leaf c2_24305_p2_2181_2337) (CertRange2.leaf c2_24305_p2_2337_2493))) (CertRange2.join (CertRange2.leaf c2_24305_p2_2493_2649) (CertRange2.join (CertRange2.leaf c2_24305_p2_2649_2805) (CertRange2.leaf c2_24305_p2_2805_2961)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_2961_3117) (CertRange2.join (CertRange2.leaf c2_24305_p2_3117_3273) (CertRange2.leaf c2_24305_p2_3273_3429))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_3429_3585) (CertRange2.leaf c2_24305_p2_3585_3741)) (CertRange2.join (CertRange2.leaf c2_24305_p2_3741_3897) (CertRange2.leaf c2_24305_p2_3897_4051)))))

end Collatz.RiseCapsShort.ChainC099
