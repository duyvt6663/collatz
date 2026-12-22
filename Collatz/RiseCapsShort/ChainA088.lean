import Collatz.RiseCapsShort.ChainA087

/-!
# Zero-Mathlib Kernel Certificate `ChainA088` (R2 (23446,23458) part 6/11 (2132 steps))
-/

namespace Collatz.RiseCapsShort.ChainA088

open Collatz.RiseCapsKernel

private theorem c2_23446_p6_10657_10819 : checkR2Fast28Range 23446 23458 10657 10819 = true := by decide +kernel
private theorem c2_23446_p6_10819_10981 : checkR2Fast28Range 23446 23458 10819 10981 = true := by decide +kernel
private theorem c2_23446_p6_10981_11143 : checkR2Fast28Range 23446 23458 10981 11143 = true := by decide +kernel
private theorem c2_23446_p6_11143_11305 : checkR2Fast28Range 23446 23458 11143 11305 = true := by decide +kernel
private theorem c2_23446_p6_11305_11467 : checkR2Fast28Range 23446 23458 11305 11467 = true := by decide +kernel
private theorem c2_23446_p6_11467_11629 : checkR2Fast28Range 23446 23458 11467 11629 = true := by decide +kernel
private theorem c2_23446_p6_11629_11791 : checkR2Fast28Range 23446 23458 11629 11791 = true := by decide +kernel
private theorem c2_23446_p6_11791_11953 : checkR2Fast28Range 23446 23458 11791 11953 = true := by decide +kernel
private theorem c2_23446_p6_11953_12115 : checkR2Fast28Range 23446 23458 11953 12115 = true := by decide +kernel
private theorem c2_23446_p6_12115_12277 : checkR2Fast28Range 23446 23458 12115 12277 = true := by decide +kernel
private theorem c2_23446_p6_12277_12439 : checkR2Fast28Range 23446 23458 12277 12439 = true := by decide +kernel
private theorem c2_23446_p6_12439_12601 : checkR2Fast28Range 23446 23458 12439 12601 = true := by decide +kernel
private theorem c2_23446_p6_12601_12763 : checkR2Fast28Range 23446 23458 12601 12763 = true := by decide +kernel
private theorem c2_23446_p6_12763_12789 : checkR2Fast28Range 23446 23458 12763 12789 = true := by decide +kernel
theorem cert_r2_23446_p6 : CertRange2 23446 23458 10657 12789 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_10657_10819) (CertRange2.join (CertRange2.leaf c2_23446_p6_10819_10981) (CertRange2.leaf c2_23446_p6_10981_11143))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_11143_11305) (CertRange2.leaf c2_23446_p6_11305_11467)) (CertRange2.join (CertRange2.leaf c2_23446_p6_11467_11629) (CertRange2.leaf c2_23446_p6_11629_11791)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_11791_11953) (CertRange2.join (CertRange2.leaf c2_23446_p6_11953_12115) (CertRange2.leaf c2_23446_p6_12115_12277))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_12277_12439) (CertRange2.leaf c2_23446_p6_12439_12601)) (CertRange2.join (CertRange2.leaf c2_23446_p6_12601_12763) (CertRange2.leaf c2_23446_p6_12763_12789)))))

end Collatz.RiseCapsShort.ChainA088
