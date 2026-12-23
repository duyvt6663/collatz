import Collatz.RiseCapsShort.ChainA097

/-!
# Zero-Mathlib Kernel Certificate `ChainA098` (R2 (14558,14573) part 4/7 (2080 steps))
-/

namespace Collatz.RiseCapsShort.ChainA098

open Collatz.RiseCapsKernel

private theorem c2_14558_p4_6239_6500 : checkR2Fast28Range 14558 14573 6239 6500 = true := by decide +kernel
private theorem c2_14558_p4_6500_6761 : checkR2Fast28Range 14558 14573 6500 6761 = true := by decide +kernel
private theorem c2_14558_p4_6761_7022 : checkR2Fast28Range 14558 14573 6761 7022 = true := by decide +kernel
private theorem c2_14558_p4_7022_7283 : checkR2Fast28Range 14558 14573 7022 7283 = true := by decide +kernel
private theorem c2_14558_p4_7283_7544 : checkR2Fast28Range 14558 14573 7283 7544 = true := by decide +kernel
private theorem c2_14558_p4_7544_7805 : checkR2Fast28Range 14558 14573 7544 7805 = true := by decide +kernel
private theorem c2_14558_p4_7805_8066 : checkR2Fast28Range 14558 14573 7805 8066 = true := by decide +kernel
private theorem c2_14558_p4_8066_8319 : checkR2Fast28Range 14558 14573 8066 8319 = true := by decide +kernel
theorem cert_r2_14558_p4 : CertRange2 14558 14573 6239 8319 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p4_6239_6500) (CertRange2.leaf c2_14558_p4_6500_6761)) (CertRange2.join (CertRange2.leaf c2_14558_p4_6761_7022) (CertRange2.leaf c2_14558_p4_7022_7283))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p4_7283_7544) (CertRange2.leaf c2_14558_p4_7544_7805)) (CertRange2.join (CertRange2.leaf c2_14558_p4_7805_8066) (CertRange2.leaf c2_14558_p4_8066_8319))))

end Collatz.RiseCapsShort.ChainA098
