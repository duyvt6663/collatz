import Collatz.RiseCapsShort.ChainC089

/-!
# Zero-Mathlib Kernel Certificate `ChainC090` (R2 (23446,23458) part 9/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainC090

open Collatz.RiseCapsKernel

private theorem c2_23446_p9_17052_17214 : checkR2Fast28Range 23446 23458 17052 17214 = true := by decide +kernel
private theorem c2_23446_p9_17214_17376 : checkR2Fast28Range 23446 23458 17214 17376 = true := by decide +kernel
private theorem c2_23446_p9_17376_17538 : checkR2Fast28Range 23446 23458 17376 17538 = true := by decide +kernel
private theorem c2_23446_p9_17538_17700 : checkR2Fast28Range 23446 23458 17538 17700 = true := by decide +kernel
private theorem c2_23446_p9_17700_17862 : checkR2Fast28Range 23446 23458 17700 17862 = true := by decide +kernel
private theorem c2_23446_p9_17862_18024 : checkR2Fast28Range 23446 23458 17862 18024 = true := by decide +kernel
private theorem c2_23446_p9_18024_18186 : checkR2Fast28Range 23446 23458 18024 18186 = true := by decide +kernel
private theorem c2_23446_p9_18186_18348 : checkR2Fast28Range 23446 23458 18186 18348 = true := by decide +kernel
private theorem c2_23446_p9_18348_18510 : checkR2Fast28Range 23446 23458 18348 18510 = true := by decide +kernel
private theorem c2_23446_p9_18510_18672 : checkR2Fast28Range 23446 23458 18510 18672 = true := by decide +kernel
private theorem c2_23446_p9_18672_18834 : checkR2Fast28Range 23446 23458 18672 18834 = true := by decide +kernel
private theorem c2_23446_p9_18834_18996 : checkR2Fast28Range 23446 23458 18834 18996 = true := by decide +kernel
private theorem c2_23446_p9_18996_19158 : checkR2Fast28Range 23446 23458 18996 19158 = true := by decide +kernel
private theorem c2_23446_p9_19158_19183 : checkR2Fast28Range 23446 23458 19158 19183 = true := by decide +kernel
theorem cert_r2_23446_p9 : CertRange2 23446 23458 17052 19183 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p9_17052_17214) (CertRange2.join (CertRange2.leaf c2_23446_p9_17214_17376) (CertRange2.leaf c2_23446_p9_17376_17538))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p9_17538_17700) (CertRange2.leaf c2_23446_p9_17700_17862)) (CertRange2.join (CertRange2.leaf c2_23446_p9_17862_18024) (CertRange2.leaf c2_23446_p9_18024_18186)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p9_18186_18348) (CertRange2.join (CertRange2.leaf c2_23446_p9_18348_18510) (CertRange2.leaf c2_23446_p9_18510_18672))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p9_18672_18834) (CertRange2.leaf c2_23446_p9_18834_18996)) (CertRange2.join (CertRange2.leaf c2_23446_p9_18996_19158) (CertRange2.leaf c2_23446_p9_19158_19183)))))

end Collatz.RiseCapsShort.ChainC090
