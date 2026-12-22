import Collatz.RiseCapsShort.ChainB080

/-!
# Zero-Mathlib Kernel Certificate `ChainB081` (R2 (23446,23458) part 2/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainB081

open Collatz.RiseCapsKernel

private theorem c2_23446_p2_2931_3093 : checkR2Fast28Range 23446 23458 2931 3093 = true := by decide +kernel
private theorem c2_23446_p2_3093_3255 : checkR2Fast28Range 23446 23458 3093 3255 = true := by decide +kernel
private theorem c2_23446_p2_3255_3417 : checkR2Fast28Range 23446 23458 3255 3417 = true := by decide +kernel
private theorem c2_23446_p2_3417_3579 : checkR2Fast28Range 23446 23458 3417 3579 = true := by decide +kernel
private theorem c2_23446_p2_3579_3741 : checkR2Fast28Range 23446 23458 3579 3741 = true := by decide +kernel
private theorem c2_23446_p2_3741_3903 : checkR2Fast28Range 23446 23458 3741 3903 = true := by decide +kernel
private theorem c2_23446_p2_3903_4065 : checkR2Fast28Range 23446 23458 3903 4065 = true := by decide +kernel
private theorem c2_23446_p2_4065_4227 : checkR2Fast28Range 23446 23458 4065 4227 = true := by decide +kernel
private theorem c2_23446_p2_4227_4389 : checkR2Fast28Range 23446 23458 4227 4389 = true := by decide +kernel
private theorem c2_23446_p2_4389_4551 : checkR2Fast28Range 23446 23458 4389 4551 = true := by decide +kernel
private theorem c2_23446_p2_4551_4713 : checkR2Fast28Range 23446 23458 4551 4713 = true := by decide +kernel
private theorem c2_23446_p2_4713_4875 : checkR2Fast28Range 23446 23458 4713 4875 = true := by decide +kernel
private theorem c2_23446_p2_4875_5037 : checkR2Fast28Range 23446 23458 4875 5037 = true := by decide +kernel
private theorem c2_23446_p2_5037_5199 : checkR2Fast28Range 23446 23458 5037 5199 = true := by decide +kernel
private theorem c2_23446_p2_5199_5361 : checkR2Fast28Range 23446 23458 5199 5361 = true := by decide +kernel
private theorem c2_23446_p2_5361_5523 : checkR2Fast28Range 23446 23458 5361 5523 = true := by decide +kernel
private theorem c2_23446_p2_5523_5685 : checkR2Fast28Range 23446 23458 5523 5685 = true := by decide +kernel
private theorem c2_23446_p2_5685_5847 : checkR2Fast28Range 23446 23458 5685 5847 = true := by decide +kernel
private theorem c2_23446_p2_5847_5862 : checkR2Fast28Range 23446 23458 5847 5862 = true := by decide +kernel
theorem cert_r2_23446_p2 : CertRange2 23446 23458 2931 5862 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_2931_3093) (CertRange2.leaf c2_23446_p2_3093_3255)) (CertRange2.join (CertRange2.leaf c2_23446_p2_3255_3417) (CertRange2.leaf c2_23446_p2_3417_3579))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_3579_3741) (CertRange2.leaf c2_23446_p2_3741_3903)) (CertRange2.join (CertRange2.leaf c2_23446_p2_3903_4065) (CertRange2.join (CertRange2.leaf c2_23446_p2_4065_4227) (CertRange2.leaf c2_23446_p2_4227_4389))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_4389_4551) (CertRange2.leaf c2_23446_p2_4551_4713)) (CertRange2.join (CertRange2.leaf c2_23446_p2_4713_4875) (CertRange2.join (CertRange2.leaf c2_23446_p2_4875_5037) (CertRange2.leaf c2_23446_p2_5037_5199)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p2_5199_5361) (CertRange2.leaf c2_23446_p2_5361_5523)) (CertRange2.join (CertRange2.leaf c2_23446_p2_5523_5685) (CertRange2.join (CertRange2.leaf c2_23446_p2_5685_5847) (CertRange2.leaf c2_23446_p2_5847_5862))))))

end Collatz.RiseCapsShort.ChainB081
