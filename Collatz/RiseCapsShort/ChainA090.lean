import Collatz.RiseCapsShort.ChainA089

/-!
# Zero-Mathlib Kernel Certificate `ChainA090` (R2 (23446,23458) part 7/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainA090

open Collatz.RiseCapsKernel

private theorem c2_23446_p7_12789_12951 : checkR2Fast28Range 23446 23458 12789 12951 = true := by decide +kernel
private theorem c2_23446_p7_12951_13113 : checkR2Fast28Range 23446 23458 12951 13113 = true := by decide +kernel
private theorem c2_23446_p7_13113_13275 : checkR2Fast28Range 23446 23458 13113 13275 = true := by decide +kernel
private theorem c2_23446_p7_13275_13437 : checkR2Fast28Range 23446 23458 13275 13437 = true := by decide +kernel
private theorem c2_23446_p7_13437_13599 : checkR2Fast28Range 23446 23458 13437 13599 = true := by decide +kernel
private theorem c2_23446_p7_13599_13761 : checkR2Fast28Range 23446 23458 13599 13761 = true := by decide +kernel
private theorem c2_23446_p7_13761_13923 : checkR2Fast28Range 23446 23458 13761 13923 = true := by decide +kernel
private theorem c2_23446_p7_13923_14085 : checkR2Fast28Range 23446 23458 13923 14085 = true := by decide +kernel
private theorem c2_23446_p7_14085_14247 : checkR2Fast28Range 23446 23458 14085 14247 = true := by decide +kernel
private theorem c2_23446_p7_14247_14409 : checkR2Fast28Range 23446 23458 14247 14409 = true := by decide +kernel
private theorem c2_23446_p7_14409_14571 : checkR2Fast28Range 23446 23458 14409 14571 = true := by decide +kernel
private theorem c2_23446_p7_14571_14733 : checkR2Fast28Range 23446 23458 14571 14733 = true := by decide +kernel
private theorem c2_23446_p7_14733_14895 : checkR2Fast28Range 23446 23458 14733 14895 = true := by decide +kernel
private theorem c2_23446_p7_14895_14920 : checkR2Fast28Range 23446 23458 14895 14920 = true := by decide +kernel
theorem cert_r2_23446_p7 : CertRange2 23446 23458 12789 14920 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_12789_12951) (CertRange2.join (CertRange2.leaf c2_23446_p7_12951_13113) (CertRange2.leaf c2_23446_p7_13113_13275))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_13275_13437) (CertRange2.leaf c2_23446_p7_13437_13599)) (CertRange2.join (CertRange2.leaf c2_23446_p7_13599_13761) (CertRange2.leaf c2_23446_p7_13761_13923)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_13923_14085) (CertRange2.join (CertRange2.leaf c2_23446_p7_14085_14247) (CertRange2.leaf c2_23446_p7_14247_14409))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_14409_14571) (CertRange2.leaf c2_23446_p7_14571_14733)) (CertRange2.join (CertRange2.leaf c2_23446_p7_14733_14895) (CertRange2.leaf c2_23446_p7_14895_14920)))))

end Collatz.RiseCapsShort.ChainA090
