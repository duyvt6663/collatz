import Collatz.RiseCapsShort.ChainA081

/-!
# Zero-Mathlib Kernel Certificate `ChainA082` (R2 (23446,23458) part 4/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainA082

open Collatz.RiseCapsKernel

private theorem c2_23446_p4_8792_8954 : checkR2Fast28Range 23446 23458 8792 8954 = true := by decide +kernel
private theorem c2_23446_p4_8954_9116 : checkR2Fast28Range 23446 23458 8954 9116 = true := by decide +kernel
private theorem c2_23446_p4_9116_9278 : checkR2Fast28Range 23446 23458 9116 9278 = true := by decide +kernel
private theorem c2_23446_p4_9278_9440 : checkR2Fast28Range 23446 23458 9278 9440 = true := by decide +kernel
private theorem c2_23446_p4_9440_9602 : checkR2Fast28Range 23446 23458 9440 9602 = true := by decide +kernel
private theorem c2_23446_p4_9602_9764 : checkR2Fast28Range 23446 23458 9602 9764 = true := by decide +kernel
private theorem c2_23446_p4_9764_9926 : checkR2Fast28Range 23446 23458 9764 9926 = true := by decide +kernel
private theorem c2_23446_p4_9926_10088 : checkR2Fast28Range 23446 23458 9926 10088 = true := by decide +kernel
private theorem c2_23446_p4_10088_10250 : checkR2Fast28Range 23446 23458 10088 10250 = true := by decide +kernel
private theorem c2_23446_p4_10250_10412 : checkR2Fast28Range 23446 23458 10250 10412 = true := by decide +kernel
private theorem c2_23446_p4_10412_10574 : checkR2Fast28Range 23446 23458 10412 10574 = true := by decide +kernel
private theorem c2_23446_p4_10574_10736 : checkR2Fast28Range 23446 23458 10574 10736 = true := by decide +kernel
private theorem c2_23446_p4_10736_10898 : checkR2Fast28Range 23446 23458 10736 10898 = true := by decide +kernel
private theorem c2_23446_p4_10898_11060 : checkR2Fast28Range 23446 23458 10898 11060 = true := by decide +kernel
private theorem c2_23446_p4_11060_11222 : checkR2Fast28Range 23446 23458 11060 11222 = true := by decide +kernel
private theorem c2_23446_p4_11222_11384 : checkR2Fast28Range 23446 23458 11222 11384 = true := by decide +kernel
private theorem c2_23446_p4_11384_11546 : checkR2Fast28Range 23446 23458 11384 11546 = true := by decide +kernel
private theorem c2_23446_p4_11546_11708 : checkR2Fast28Range 23446 23458 11546 11708 = true := by decide +kernel
private theorem c2_23446_p4_11708_11723 : checkR2Fast28Range 23446 23458 11708 11723 = true := by decide +kernel
theorem cert_r2_23446_p4 : CertRange2 23446 23458 8792 11723 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_8792_8954) (CertRange2.leaf c2_23446_p4_8954_9116)) (CertRange2.join (CertRange2.leaf c2_23446_p4_9116_9278) (CertRange2.leaf c2_23446_p4_9278_9440))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_9440_9602) (CertRange2.leaf c2_23446_p4_9602_9764)) (CertRange2.join (CertRange2.leaf c2_23446_p4_9764_9926) (CertRange2.join (CertRange2.leaf c2_23446_p4_9926_10088) (CertRange2.leaf c2_23446_p4_10088_10250))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_10250_10412) (CertRange2.leaf c2_23446_p4_10412_10574)) (CertRange2.join (CertRange2.leaf c2_23446_p4_10574_10736) (CertRange2.join (CertRange2.leaf c2_23446_p4_10736_10898) (CertRange2.leaf c2_23446_p4_10898_11060)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_11060_11222) (CertRange2.leaf c2_23446_p4_11222_11384)) (CertRange2.join (CertRange2.leaf c2_23446_p4_11384_11546) (CertRange2.join (CertRange2.leaf c2_23446_p4_11546_11708) (CertRange2.leaf c2_23446_p4_11708_11723))))))

end Collatz.RiseCapsShort.ChainA082
