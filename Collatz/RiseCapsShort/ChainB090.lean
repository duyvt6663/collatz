import Collatz.RiseCapsShort.ChainB089

/-!
# Zero-Mathlib Kernel Certificate `ChainB090` (R2 (5613,5626) part 2/2 (2807 steps))
-/

namespace Collatz.RiseCapsShort.ChainB090

open Collatz.RiseCapsKernel

private theorem c2_5613_p2_2806_3106 : checkR2Fast28Range 5613 5626 2806 3106 = true := by decide +kernel
private theorem c2_5613_p2_3106_3406 : checkR2Fast28Range 5613 5626 3106 3406 = true := by decide +kernel
private theorem c2_5613_p2_3406_3706 : checkR2Fast28Range 5613 5626 3406 3706 = true := by decide +kernel
private theorem c2_5613_p2_3706_4006 : checkR2Fast28Range 5613 5626 3706 4006 = true := by decide +kernel
private theorem c2_5613_p2_4006_4306 : checkR2Fast28Range 5613 5626 4006 4306 = true := by decide +kernel
private theorem c2_5613_p2_4306_4606 : checkR2Fast28Range 5613 5626 4306 4606 = true := by decide +kernel
private theorem c2_5613_p2_4606_4906 : checkR2Fast28Range 5613 5626 4606 4906 = true := by decide +kernel
private theorem c2_5613_p2_4906_5206 : checkR2Fast28Range 5613 5626 4906 5206 = true := by decide +kernel
private theorem c2_5613_p2_5206_5506 : checkR2Fast28Range 5613 5626 5206 5506 = true := by decide +kernel
private theorem c2_5613_p2_5506_5613 : checkR2Fast28Range 5613 5626 5506 5613 = true := by decide +kernel
theorem cert_r2_5613_p2 : CertRange2 5613 5626 2806 5613 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p2_2806_3106) (CertRange2.leaf c2_5613_p2_3106_3406)) (CertRange2.join (CertRange2.leaf c2_5613_p2_3406_3706) (CertRange2.join (CertRange2.leaf c2_5613_p2_3706_4006) (CertRange2.leaf c2_5613_p2_4006_4306)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_5613_p2_4306_4606) (CertRange2.leaf c2_5613_p2_4606_4906)) (CertRange2.join (CertRange2.leaf c2_5613_p2_4906_5206) (CertRange2.join (CertRange2.leaf c2_5613_p2_5206_5506) (CertRange2.leaf c2_5613_p2_5506_5613)))))

end Collatz.RiseCapsShort.ChainB090
