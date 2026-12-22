import Collatz.RiseCapsShort.ChainA098

/-!
# Zero-Mathlib Kernel Certificate `ChainA099` (R2 (14558,14573) part 2/7 (2079 steps))
-/

namespace Collatz.RiseCapsShort.ChainA099

open Collatz.RiseCapsKernel

private theorem c2_14558_p2_2080_2341 : checkR2Fast28Range 14558 14573 2080 2341 = true := by decide +kernel
private theorem c2_14558_p2_2341_2602 : checkR2Fast28Range 14558 14573 2341 2602 = true := by decide +kernel
private theorem c2_14558_p2_2602_2863 : checkR2Fast28Range 14558 14573 2602 2863 = true := by decide +kernel
private theorem c2_14558_p2_2863_3124 : checkR2Fast28Range 14558 14573 2863 3124 = true := by decide +kernel
private theorem c2_14558_p2_3124_3385 : checkR2Fast28Range 14558 14573 3124 3385 = true := by decide +kernel
private theorem c2_14558_p2_3385_3646 : checkR2Fast28Range 14558 14573 3385 3646 = true := by decide +kernel
private theorem c2_14558_p2_3646_3907 : checkR2Fast28Range 14558 14573 3646 3907 = true := by decide +kernel
private theorem c2_14558_p2_3907_4159 : checkR2Fast28Range 14558 14573 3907 4159 = true := by decide +kernel
theorem cert_r2_14558_p2 : CertRange2 14558 14573 2080 4159 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p2_2080_2341) (CertRange2.leaf c2_14558_p2_2341_2602)) (CertRange2.join (CertRange2.leaf c2_14558_p2_2602_2863) (CertRange2.leaf c2_14558_p2_2863_3124))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p2_3124_3385) (CertRange2.leaf c2_14558_p2_3385_3646)) (CertRange2.join (CertRange2.leaf c2_14558_p2_3646_3907) (CertRange2.leaf c2_14558_p2_3907_4159))))

end Collatz.RiseCapsShort.ChainA099
