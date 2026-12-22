import Collatz.RiseCapsShort.ChainC086

/-!
# Zero-Mathlib Kernel Certificate `ChainC087` (R2 (23446,23458) part 2/11 (2132 steps))
-/

namespace Collatz.RiseCapsShort.ChainC087

open Collatz.RiseCapsKernel

private theorem c2_23446_p2_2131_2293 : checkR2Fast28Range 23446 23458 2131 2293 = true := by decide +kernel
private theorem c2_23446_p2_2293_2455 : checkR2Fast28Range 23446 23458 2293 2455 = true := by decide +kernel
private theorem c2_23446_p2_2455_2617 : checkR2Fast28Range 23446 23458 2455 2617 = true := by decide +kernel
private theorem c2_23446_p2_2617_2779 : checkR2Fast28Range 23446 23458 2617 2779 = true := by decide +kernel
private theorem c2_23446_p2_2779_2941 : checkR2Fast28Range 23446 23458 2779 2941 = true := by decide +kernel
private theorem c2_23446_p2_2941_3103 : checkR2Fast28Range 23446 23458 2941 3103 = true := by decide +kernel
private theorem c2_23446_p2_3103_3265 : checkR2Fast28Range 23446 23458 3103 3265 = true := by decide +kernel
private theorem c2_23446_p2_3265_3427 : checkR2Fast28Range 23446 23458 3265 3427 = true := by decide +kernel
private theorem c2_23446_p2_3427_3589 : checkR2Fast28Range 23446 23458 3427 3589 = true := by decide +kernel
private theorem c2_23446_p2_3589_3751 : checkR2Fast28Range 23446 23458 3589 3751 = true := by decide +kernel
private theorem c2_23446_p2_3751_3913 : checkR2Fast28Range 23446 23458 3751 3913 = true := by decide +kernel
private theorem c2_23446_p2_3913_4075 : checkR2Fast28Range 23446 23458 3913 4075 = true := by decide +kernel
private theorem c2_23446_p2_4075_4237 : checkR2Fast28Range 23446 23458 4075 4237 = true := by decide +kernel
private theorem c2_23446_p2_4237_4263 : checkR2Fast28Range 23446 23458 4237 4263 = true := by decide +kernel
theorem cert_r2_23446_p2 : CertRange2 23446 23458 2131 4263 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_2131_2293) (CertRange2.join (CertRange2.leaf c2_23446_p2_2293_2455) (CertRange2.leaf c2_23446_p2_2455_2617))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_2617_2779) (CertRange2.leaf c2_23446_p2_2779_2941)) (CertRange2.join (CertRange2.leaf c2_23446_p2_2941_3103) (CertRange2.leaf c2_23446_p2_3103_3265)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_3265_3427) (CertRange2.join (CertRange2.leaf c2_23446_p2_3427_3589) (CertRange2.leaf c2_23446_p2_3589_3751))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_3751_3913) (CertRange2.leaf c2_23446_p2_3913_4075)) (CertRange2.join (CertRange2.leaf c2_23446_p2_4075_4237) (CertRange2.leaf c2_23446_p2_4237_4263)))))

end Collatz.RiseCapsShort.ChainC087
