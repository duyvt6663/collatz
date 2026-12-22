import Collatz.RiseCapsShort.ChainA083

/-!
# Zero-Mathlib Kernel Certificate `ChainA084` (R2 (23446,23458) part 3/8 (2930 steps))
-/

namespace Collatz.RiseCapsShort.ChainA084

open Collatz.RiseCapsKernel

private theorem c2_23446_p3_5862_6024 : checkR2Fast28Range 23446 23458 5862 6024 = true := by decide +kernel
private theorem c2_23446_p3_6024_6186 : checkR2Fast28Range 23446 23458 6024 6186 = true := by decide +kernel
private theorem c2_23446_p3_6186_6348 : checkR2Fast28Range 23446 23458 6186 6348 = true := by decide +kernel
private theorem c2_23446_p3_6348_6510 : checkR2Fast28Range 23446 23458 6348 6510 = true := by decide +kernel
private theorem c2_23446_p3_6510_6672 : checkR2Fast28Range 23446 23458 6510 6672 = true := by decide +kernel
private theorem c2_23446_p3_6672_6834 : checkR2Fast28Range 23446 23458 6672 6834 = true := by decide +kernel
private theorem c2_23446_p3_6834_6996 : checkR2Fast28Range 23446 23458 6834 6996 = true := by decide +kernel
private theorem c2_23446_p3_6996_7158 : checkR2Fast28Range 23446 23458 6996 7158 = true := by decide +kernel
private theorem c2_23446_p3_7158_7320 : checkR2Fast28Range 23446 23458 7158 7320 = true := by decide +kernel
private theorem c2_23446_p3_7320_7482 : checkR2Fast28Range 23446 23458 7320 7482 = true := by decide +kernel
private theorem c2_23446_p3_7482_7644 : checkR2Fast28Range 23446 23458 7482 7644 = true := by decide +kernel
private theorem c2_23446_p3_7644_7806 : checkR2Fast28Range 23446 23458 7644 7806 = true := by decide +kernel
private theorem c2_23446_p3_7806_7968 : checkR2Fast28Range 23446 23458 7806 7968 = true := by decide +kernel
private theorem c2_23446_p3_7968_8130 : checkR2Fast28Range 23446 23458 7968 8130 = true := by decide +kernel
private theorem c2_23446_p3_8130_8292 : checkR2Fast28Range 23446 23458 8130 8292 = true := by decide +kernel
private theorem c2_23446_p3_8292_8454 : checkR2Fast28Range 23446 23458 8292 8454 = true := by decide +kernel
private theorem c2_23446_p3_8454_8616 : checkR2Fast28Range 23446 23458 8454 8616 = true := by decide +kernel
private theorem c2_23446_p3_8616_8778 : checkR2Fast28Range 23446 23458 8616 8778 = true := by decide +kernel
private theorem c2_23446_p3_8778_8792 : checkR2Fast28Range 23446 23458 8778 8792 = true := by decide +kernel
theorem cert_r2_23446_p3 : CertRange2 23446 23458 5862 8792 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_5862_6024) (CertRange2.leaf c2_23446_p3_6024_6186)) (CertRange2.join (CertRange2.leaf c2_23446_p3_6186_6348) (CertRange2.leaf c2_23446_p3_6348_6510))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_6510_6672) (CertRange2.leaf c2_23446_p3_6672_6834)) (CertRange2.join (CertRange2.leaf c2_23446_p3_6834_6996) (CertRange2.join (CertRange2.leaf c2_23446_p3_6996_7158) (CertRange2.leaf c2_23446_p3_7158_7320))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_7320_7482) (CertRange2.leaf c2_23446_p3_7482_7644)) (CertRange2.join (CertRange2.leaf c2_23446_p3_7644_7806) (CertRange2.join (CertRange2.leaf c2_23446_p3_7806_7968) (CertRange2.leaf c2_23446_p3_7968_8130)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p3_8130_8292) (CertRange2.leaf c2_23446_p3_8292_8454)) (CertRange2.join (CertRange2.leaf c2_23446_p3_8454_8616) (CertRange2.join (CertRange2.leaf c2_23446_p3_8616_8778) (CertRange2.leaf c2_23446_p3_8778_8792))))))

end Collatz.RiseCapsShort.ChainA084
