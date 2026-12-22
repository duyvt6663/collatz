import Collatz.RiseCapsShort.ChainB086

/-!
# Zero-Mathlib Kernel Certificate `ChainB087` (R2 (14558,14573) part 3/5 (2912 steps))
-/

namespace Collatz.RiseCapsShort.ChainB087

open Collatz.RiseCapsKernel

private theorem c2_14558_p3_5823_6084 : checkR2Fast28Range 14558 14573 5823 6084 = true := by decide +kernel
private theorem c2_14558_p3_6084_6345 : checkR2Fast28Range 14558 14573 6084 6345 = true := by decide +kernel
private theorem c2_14558_p3_6345_6606 : checkR2Fast28Range 14558 14573 6345 6606 = true := by decide +kernel
private theorem c2_14558_p3_6606_6867 : checkR2Fast28Range 14558 14573 6606 6867 = true := by decide +kernel
private theorem c2_14558_p3_6867_7128 : checkR2Fast28Range 14558 14573 6867 7128 = true := by decide +kernel
private theorem c2_14558_p3_7128_7389 : checkR2Fast28Range 14558 14573 7128 7389 = true := by decide +kernel
private theorem c2_14558_p3_7389_7650 : checkR2Fast28Range 14558 14573 7389 7650 = true := by decide +kernel
private theorem c2_14558_p3_7650_7911 : checkR2Fast28Range 14558 14573 7650 7911 = true := by decide +kernel
private theorem c2_14558_p3_7911_8172 : checkR2Fast28Range 14558 14573 7911 8172 = true := by decide +kernel
private theorem c2_14558_p3_8172_8433 : checkR2Fast28Range 14558 14573 8172 8433 = true := by decide +kernel
private theorem c2_14558_p3_8433_8694 : checkR2Fast28Range 14558 14573 8433 8694 = true := by decide +kernel
private theorem c2_14558_p3_8694_8735 : checkR2Fast28Range 14558 14573 8694 8735 = true := by decide +kernel
theorem cert_r2_14558_p3 : CertRange2 14558 14573 5823 8735 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p3_5823_6084) (CertRange2.join (CertRange2.leaf c2_14558_p3_6084_6345) (CertRange2.leaf c2_14558_p3_6345_6606))) (CertRange2.join (CertRange2.leaf c2_14558_p3_6606_6867) (CertRange2.join (CertRange2.leaf c2_14558_p3_6867_7128) (CertRange2.leaf c2_14558_p3_7128_7389)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p3_7389_7650) (CertRange2.join (CertRange2.leaf c2_14558_p3_7650_7911) (CertRange2.leaf c2_14558_p3_7911_8172))) (CertRange2.join (CertRange2.leaf c2_14558_p3_8172_8433) (CertRange2.join (CertRange2.leaf c2_14558_p3_8433_8694) (CertRange2.leaf c2_14558_p3_8694_8735)))))

end Collatz.RiseCapsShort.ChainB087
