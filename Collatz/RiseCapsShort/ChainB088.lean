import Collatz.RiseCapsShort.ChainB087

/-!
# Zero-Mathlib Kernel Certificate `ChainB088` (R2 (23446,23458) part 4/11 (2132 steps))
-/

namespace Collatz.RiseCapsShort.ChainB088

open Collatz.RiseCapsKernel

private theorem c2_23446_p4_6394_6556 : checkR2Fast28Range 23446 23458 6394 6556 = true := by decide +kernel
private theorem c2_23446_p4_6556_6718 : checkR2Fast28Range 23446 23458 6556 6718 = true := by decide +kernel
private theorem c2_23446_p4_6718_6880 : checkR2Fast28Range 23446 23458 6718 6880 = true := by decide +kernel
private theorem c2_23446_p4_6880_7042 : checkR2Fast28Range 23446 23458 6880 7042 = true := by decide +kernel
private theorem c2_23446_p4_7042_7204 : checkR2Fast28Range 23446 23458 7042 7204 = true := by decide +kernel
private theorem c2_23446_p4_7204_7366 : checkR2Fast28Range 23446 23458 7204 7366 = true := by decide +kernel
private theorem c2_23446_p4_7366_7528 : checkR2Fast28Range 23446 23458 7366 7528 = true := by decide +kernel
private theorem c2_23446_p4_7528_7690 : checkR2Fast28Range 23446 23458 7528 7690 = true := by decide +kernel
private theorem c2_23446_p4_7690_7852 : checkR2Fast28Range 23446 23458 7690 7852 = true := by decide +kernel
private theorem c2_23446_p4_7852_8014 : checkR2Fast28Range 23446 23458 7852 8014 = true := by decide +kernel
private theorem c2_23446_p4_8014_8176 : checkR2Fast28Range 23446 23458 8014 8176 = true := by decide +kernel
private theorem c2_23446_p4_8176_8338 : checkR2Fast28Range 23446 23458 8176 8338 = true := by decide +kernel
private theorem c2_23446_p4_8338_8500 : checkR2Fast28Range 23446 23458 8338 8500 = true := by decide +kernel
private theorem c2_23446_p4_8500_8526 : checkR2Fast28Range 23446 23458 8500 8526 = true := by decide +kernel
theorem cert_r2_23446_p4 : CertRange2 23446 23458 6394 8526 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_6394_6556) (CertRange2.join (CertRange2.leaf c2_23446_p4_6556_6718) (CertRange2.leaf c2_23446_p4_6718_6880))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_6880_7042) (CertRange2.leaf c2_23446_p4_7042_7204)) (CertRange2.join (CertRange2.leaf c2_23446_p4_7204_7366) (CertRange2.leaf c2_23446_p4_7366_7528)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_7528_7690) (CertRange2.join (CertRange2.leaf c2_23446_p4_7690_7852) (CertRange2.leaf c2_23446_p4_7852_8014))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p4_8014_8176) (CertRange2.leaf c2_23446_p4_8176_8338)) (CertRange2.join (CertRange2.leaf c2_23446_p4_8338_8500) (CertRange2.leaf c2_23446_p4_8500_8526)))))

end Collatz.RiseCapsShort.ChainB088
