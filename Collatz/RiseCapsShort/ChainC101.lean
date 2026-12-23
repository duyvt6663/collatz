import Collatz.RiseCapsShort.ChainC100

/-!
# Zero-Mathlib Kernel Certificate `ChainC101` (R2 (24305,24328) part 3/12 (2025 steps))
-/

namespace Collatz.RiseCapsShort.ChainC101

open Collatz.RiseCapsKernel

private theorem c2_24305_p3_4051_4207 : checkR2Fast28Range 24305 24328 4051 4207 = true := by decide +kernel
private theorem c2_24305_p3_4207_4363 : checkR2Fast28Range 24305 24328 4207 4363 = true := by decide +kernel
private theorem c2_24305_p3_4363_4519 : checkR2Fast28Range 24305 24328 4363 4519 = true := by decide +kernel
private theorem c2_24305_p3_4519_4675 : checkR2Fast28Range 24305 24328 4519 4675 = true := by decide +kernel
private theorem c2_24305_p3_4675_4831 : checkR2Fast28Range 24305 24328 4675 4831 = true := by decide +kernel
private theorem c2_24305_p3_4831_4987 : checkR2Fast28Range 24305 24328 4831 4987 = true := by decide +kernel
private theorem c2_24305_p3_4987_5143 : checkR2Fast28Range 24305 24328 4987 5143 = true := by decide +kernel
private theorem c2_24305_p3_5143_5299 : checkR2Fast28Range 24305 24328 5143 5299 = true := by decide +kernel
private theorem c2_24305_p3_5299_5455 : checkR2Fast28Range 24305 24328 5299 5455 = true := by decide +kernel
private theorem c2_24305_p3_5455_5611 : checkR2Fast28Range 24305 24328 5455 5611 = true := by decide +kernel
private theorem c2_24305_p3_5611_5767 : checkR2Fast28Range 24305 24328 5611 5767 = true := by decide +kernel
private theorem c2_24305_p3_5767_5923 : checkR2Fast28Range 24305 24328 5767 5923 = true := by decide +kernel
private theorem c2_24305_p3_5923_6076 : checkR2Fast28Range 24305 24328 5923 6076 = true := by decide +kernel
theorem cert_r2_24305_p3 : CertRange2 24305 24328 4051 6076 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_4051_4207) (CertRange2.join (CertRange2.leaf c2_24305_p3_4207_4363) (CertRange2.leaf c2_24305_p3_4363_4519))) (CertRange2.join (CertRange2.leaf c2_24305_p3_4519_4675) (CertRange2.join (CertRange2.leaf c2_24305_p3_4675_4831) (CertRange2.leaf c2_24305_p3_4831_4987)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_4987_5143) (CertRange2.join (CertRange2.leaf c2_24305_p3_5143_5299) (CertRange2.leaf c2_24305_p3_5299_5455))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_5455_5611) (CertRange2.leaf c2_24305_p3_5611_5767)) (CertRange2.join (CertRange2.leaf c2_24305_p3_5767_5923) (CertRange2.leaf c2_24305_p3_5923_6076)))))

end Collatz.RiseCapsShort.ChainC101
