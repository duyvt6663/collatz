import Collatz.RiseCapsShort.ChainC096

/-!
# Zero-Mathlib Kernel Certificate `ChainC097` (R2 (14558,14573) part 3/7 (2080 steps))
-/

namespace Collatz.RiseCapsShort.ChainC097

open Collatz.RiseCapsKernel

private theorem c2_14558_p3_4159_4420 : checkR2Fast28Range 14558 14573 4159 4420 = true := by decide +kernel
private theorem c2_14558_p3_4420_4681 : checkR2Fast28Range 14558 14573 4420 4681 = true := by decide +kernel
private theorem c2_14558_p3_4681_4942 : checkR2Fast28Range 14558 14573 4681 4942 = true := by decide +kernel
private theorem c2_14558_p3_4942_5203 : checkR2Fast28Range 14558 14573 4942 5203 = true := by decide +kernel
private theorem c2_14558_p3_5203_5464 : checkR2Fast28Range 14558 14573 5203 5464 = true := by decide +kernel
private theorem c2_14558_p3_5464_5725 : checkR2Fast28Range 14558 14573 5464 5725 = true := by decide +kernel
private theorem c2_14558_p3_5725_5986 : checkR2Fast28Range 14558 14573 5725 5986 = true := by decide +kernel
private theorem c2_14558_p3_5986_6239 : checkR2Fast28Range 14558 14573 5986 6239 = true := by decide +kernel
theorem cert_r2_14558_p3 : CertRange2 14558 14573 4159 6239 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p3_4159_4420) (CertRange2.leaf c2_14558_p3_4420_4681)) (CertRange2.join (CertRange2.leaf c2_14558_p3_4681_4942) (CertRange2.leaf c2_14558_p3_4942_5203))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p3_5203_5464) (CertRange2.leaf c2_14558_p3_5464_5725)) (CertRange2.join (CertRange2.leaf c2_14558_p3_5725_5986) (CertRange2.leaf c2_14558_p3_5986_6239))))

end Collatz.RiseCapsShort.ChainC097
