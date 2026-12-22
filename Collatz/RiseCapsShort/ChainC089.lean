import Collatz.RiseCapsShort.ChainC088

/-!
# Zero-Mathlib Kernel Certificate `ChainC089` (R2 (23446,23458) part 3/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainC089

open Collatz.RiseCapsKernel

private theorem c2_23446_p3_4263_4425 : checkR2Fast28Range 23446 23458 4263 4425 = true := by decide +kernel
private theorem c2_23446_p3_4425_4587 : checkR2Fast28Range 23446 23458 4425 4587 = true := by decide +kernel
private theorem c2_23446_p3_4587_4749 : checkR2Fast28Range 23446 23458 4587 4749 = true := by decide +kernel
private theorem c2_23446_p3_4749_4911 : checkR2Fast28Range 23446 23458 4749 4911 = true := by decide +kernel
private theorem c2_23446_p3_4911_5073 : checkR2Fast28Range 23446 23458 4911 5073 = true := by decide +kernel
private theorem c2_23446_p3_5073_5235 : checkR2Fast28Range 23446 23458 5073 5235 = true := by decide +kernel
private theorem c2_23446_p3_5235_5397 : checkR2Fast28Range 23446 23458 5235 5397 = true := by decide +kernel
private theorem c2_23446_p3_5397_5559 : checkR2Fast28Range 23446 23458 5397 5559 = true := by decide +kernel
private theorem c2_23446_p3_5559_5721 : checkR2Fast28Range 23446 23458 5559 5721 = true := by decide +kernel
private theorem c2_23446_p3_5721_5883 : checkR2Fast28Range 23446 23458 5721 5883 = true := by decide +kernel
private theorem c2_23446_p3_5883_6045 : checkR2Fast28Range 23446 23458 5883 6045 = true := by decide +kernel
private theorem c2_23446_p3_6045_6207 : checkR2Fast28Range 23446 23458 6045 6207 = true := by decide +kernel
private theorem c2_23446_p3_6207_6369 : checkR2Fast28Range 23446 23458 6207 6369 = true := by decide +kernel
private theorem c2_23446_p3_6369_6394 : checkR2Fast28Range 23446 23458 6369 6394 = true := by decide +kernel
theorem cert_r2_23446_p3 : CertRange2 23446 23458 4263 6394 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_4263_4425) (CertRange2.join (CertRange2.leaf c2_23446_p3_4425_4587) (CertRange2.leaf c2_23446_p3_4587_4749))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_4749_4911) (CertRange2.leaf c2_23446_p3_4911_5073)) (CertRange2.join (CertRange2.leaf c2_23446_p3_5073_5235) (CertRange2.leaf c2_23446_p3_5235_5397)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_5397_5559) (CertRange2.join (CertRange2.leaf c2_23446_p3_5559_5721) (CertRange2.leaf c2_23446_p3_5721_5883))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_5883_6045) (CertRange2.leaf c2_23446_p3_6045_6207)) (CertRange2.join (CertRange2.leaf c2_23446_p3_6207_6369) (CertRange2.leaf c2_23446_p3_6369_6394)))))

end Collatz.RiseCapsShort.ChainC089
