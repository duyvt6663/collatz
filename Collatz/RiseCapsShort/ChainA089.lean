import Collatz.RiseCapsShort.ChainA088

/-!
# Zero-Mathlib Kernel Certificate `ChainA089` (R2 (14558,14573) part 4/5 (2911 steps))
-/

namespace Collatz.RiseCapsShort.ChainA089

open Collatz.RiseCapsKernel

private theorem c2_14558_p4_8735_8996 : checkR2Fast28Range 14558 14573 8735 8996 = true := by decide +kernel
private theorem c2_14558_p4_8996_9257 : checkR2Fast28Range 14558 14573 8996 9257 = true := by decide +kernel
private theorem c2_14558_p4_9257_9518 : checkR2Fast28Range 14558 14573 9257 9518 = true := by decide +kernel
private theorem c2_14558_p4_9518_9779 : checkR2Fast28Range 14558 14573 9518 9779 = true := by decide +kernel
private theorem c2_14558_p4_9779_10040 : checkR2Fast28Range 14558 14573 9779 10040 = true := by decide +kernel
private theorem c2_14558_p4_10040_10301 : checkR2Fast28Range 14558 14573 10040 10301 = true := by decide +kernel
private theorem c2_14558_p4_10301_10562 : checkR2Fast28Range 14558 14573 10301 10562 = true := by decide +kernel
private theorem c2_14558_p4_10562_10823 : checkR2Fast28Range 14558 14573 10562 10823 = true := by decide +kernel
private theorem c2_14558_p4_10823_11084 : checkR2Fast28Range 14558 14573 10823 11084 = true := by decide +kernel
private theorem c2_14558_p4_11084_11345 : checkR2Fast28Range 14558 14573 11084 11345 = true := by decide +kernel
private theorem c2_14558_p4_11345_11606 : checkR2Fast28Range 14558 14573 11345 11606 = true := by decide +kernel
private theorem c2_14558_p4_11606_11646 : checkR2Fast28Range 14558 14573 11606 11646 = true := by decide +kernel
theorem cert_r2_14558_p4 : CertRange2 14558 14573 8735 11646 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p4_8735_8996) (CertRange2.join (CertRange2.leaf c2_14558_p4_8996_9257) (CertRange2.leaf c2_14558_p4_9257_9518))) (CertRange2.join (CertRange2.leaf c2_14558_p4_9518_9779) (CertRange2.join (CertRange2.leaf c2_14558_p4_9779_10040) (CertRange2.leaf c2_14558_p4_10040_10301)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p4_10301_10562) (CertRange2.join (CertRange2.leaf c2_14558_p4_10562_10823) (CertRange2.leaf c2_14558_p4_10823_11084))) (CertRange2.join (CertRange2.leaf c2_14558_p4_11084_11345) (CertRange2.join (CertRange2.leaf c2_14558_p4_11345_11606) (CertRange2.leaf c2_14558_p4_11606_11646)))))

end Collatz.RiseCapsShort.ChainA089
