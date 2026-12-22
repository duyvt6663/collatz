import Collatz.RiseCapsShort.ChainB087

/-!
# Zero-Mathlib Kernel Certificate `ChainB088` (R2 (14558,14573) part 2/5 (2911 steps))
-/

namespace Collatz.RiseCapsShort.ChainB088

open Collatz.RiseCapsKernel

private theorem c2_14558_p2_2912_3173 : checkR2Fast28Range 14558 14573 2912 3173 = true := by decide +kernel
private theorem c2_14558_p2_3173_3434 : checkR2Fast28Range 14558 14573 3173 3434 = true := by decide +kernel
private theorem c2_14558_p2_3434_3695 : checkR2Fast28Range 14558 14573 3434 3695 = true := by decide +kernel
private theorem c2_14558_p2_3695_3956 : checkR2Fast28Range 14558 14573 3695 3956 = true := by decide +kernel
private theorem c2_14558_p2_3956_4217 : checkR2Fast28Range 14558 14573 3956 4217 = true := by decide +kernel
private theorem c2_14558_p2_4217_4478 : checkR2Fast28Range 14558 14573 4217 4478 = true := by decide +kernel
private theorem c2_14558_p2_4478_4739 : checkR2Fast28Range 14558 14573 4478 4739 = true := by decide +kernel
private theorem c2_14558_p2_4739_5000 : checkR2Fast28Range 14558 14573 4739 5000 = true := by decide +kernel
private theorem c2_14558_p2_5000_5261 : checkR2Fast28Range 14558 14573 5000 5261 = true := by decide +kernel
private theorem c2_14558_p2_5261_5522 : checkR2Fast28Range 14558 14573 5261 5522 = true := by decide +kernel
private theorem c2_14558_p2_5522_5783 : checkR2Fast28Range 14558 14573 5522 5783 = true := by decide +kernel
private theorem c2_14558_p2_5783_5823 : checkR2Fast28Range 14558 14573 5783 5823 = true := by decide +kernel
theorem cert_r2_14558_p2 : CertRange2 14558 14573 2912 5823 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p2_2912_3173) (CertRange2.join (CertRange2.leaf c2_14558_p2_3173_3434) (CertRange2.leaf c2_14558_p2_3434_3695))) (CertRange2.join (CertRange2.leaf c2_14558_p2_3695_3956) (CertRange2.join (CertRange2.leaf c2_14558_p2_3956_4217) (CertRange2.leaf c2_14558_p2_4217_4478)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p2_4478_4739) (CertRange2.join (CertRange2.leaf c2_14558_p2_4739_5000) (CertRange2.leaf c2_14558_p2_5000_5261))) (CertRange2.join (CertRange2.leaf c2_14558_p2_5261_5522) (CertRange2.join (CertRange2.leaf c2_14558_p2_5522_5783) (CertRange2.leaf c2_14558_p2_5783_5823)))))

end Collatz.RiseCapsShort.ChainB088
