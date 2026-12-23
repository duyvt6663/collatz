import Collatz.RiseCapsShort.ChainB090

/-!
# Zero-Mathlib Kernel Certificate `ChainB091` (R2 (23446,23458) part 11/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainB091

open Collatz.RiseCapsKernel

private theorem c2_23446_p11_21315_21477 : checkR2Fast28Range 23446 23458 21315 21477 = true := by decide +kernel
private theorem c2_23446_p11_21477_21639 : checkR2Fast28Range 23446 23458 21477 21639 = true := by decide +kernel
private theorem c2_23446_p11_21639_21801 : checkR2Fast28Range 23446 23458 21639 21801 = true := by decide +kernel
private theorem c2_23446_p11_21801_21963 : checkR2Fast28Range 23446 23458 21801 21963 = true := by decide +kernel
private theorem c2_23446_p11_21963_22125 : checkR2Fast28Range 23446 23458 21963 22125 = true := by decide +kernel
private theorem c2_23446_p11_22125_22287 : checkR2Fast28Range 23446 23458 22125 22287 = true := by decide +kernel
private theorem c2_23446_p11_22287_22449 : checkR2Fast28Range 23446 23458 22287 22449 = true := by decide +kernel
private theorem c2_23446_p11_22449_22611 : checkR2Fast28Range 23446 23458 22449 22611 = true := by decide +kernel
private theorem c2_23446_p11_22611_22773 : checkR2Fast28Range 23446 23458 22611 22773 = true := by decide +kernel
private theorem c2_23446_p11_22773_22935 : checkR2Fast28Range 23446 23458 22773 22935 = true := by decide +kernel
private theorem c2_23446_p11_22935_23097 : checkR2Fast28Range 23446 23458 22935 23097 = true := by decide +kernel
private theorem c2_23446_p11_23097_23259 : checkR2Fast28Range 23446 23458 23097 23259 = true := by decide +kernel
private theorem c2_23446_p11_23259_23421 : checkR2Fast28Range 23446 23458 23259 23421 = true := by decide +kernel
private theorem c2_23446_p11_23421_23446 : checkR2Fast28Range 23446 23458 23421 23446 = true := by decide +kernel
theorem cert_r2_23446_p11 : CertRange2 23446 23458 21315 23446 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p11_21315_21477) (CertRange2.join (CertRange2.leaf c2_23446_p11_21477_21639) (CertRange2.leaf c2_23446_p11_21639_21801))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p11_21801_21963) (CertRange2.leaf c2_23446_p11_21963_22125)) (CertRange2.join (CertRange2.leaf c2_23446_p11_22125_22287) (CertRange2.leaf c2_23446_p11_22287_22449)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p11_22449_22611) (CertRange2.join (CertRange2.leaf c2_23446_p11_22611_22773) (CertRange2.leaf c2_23446_p11_22773_22935))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p11_22935_23097) (CertRange2.leaf c2_23446_p11_23097_23259)) (CertRange2.join (CertRange2.leaf c2_23446_p11_23259_23421) (CertRange2.leaf c2_23446_p11_23421_23446)))))

end Collatz.RiseCapsShort.ChainB091
