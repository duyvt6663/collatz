import Collatz.RiseCapsShort.ChainB081

/-!
# Zero-Mathlib Kernel Certificate `ChainB082` (R2 (23446,23458) part 5/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainB082

open Collatz.RiseCapsKernel

private theorem c2_23446_p5_11723_11885 : checkR2Fast28Range 23446 23458 11723 11885 = true := by decide +kernel
private theorem c2_23446_p5_11885_12047 : checkR2Fast28Range 23446 23458 11885 12047 = true := by decide +kernel
private theorem c2_23446_p5_12047_12209 : checkR2Fast28Range 23446 23458 12047 12209 = true := by decide +kernel
private theorem c2_23446_p5_12209_12371 : checkR2Fast28Range 23446 23458 12209 12371 = true := by decide +kernel
private theorem c2_23446_p5_12371_12533 : checkR2Fast28Range 23446 23458 12371 12533 = true := by decide +kernel
private theorem c2_23446_p5_12533_12695 : checkR2Fast28Range 23446 23458 12533 12695 = true := by decide +kernel
private theorem c2_23446_p5_12695_12857 : checkR2Fast28Range 23446 23458 12695 12857 = true := by decide +kernel
private theorem c2_23446_p5_12857_13019 : checkR2Fast28Range 23446 23458 12857 13019 = true := by decide +kernel
private theorem c2_23446_p5_13019_13181 : checkR2Fast28Range 23446 23458 13019 13181 = true := by decide +kernel
private theorem c2_23446_p5_13181_13343 : checkR2Fast28Range 23446 23458 13181 13343 = true := by decide +kernel
private theorem c2_23446_p5_13343_13505 : checkR2Fast28Range 23446 23458 13343 13505 = true := by decide +kernel
private theorem c2_23446_p5_13505_13667 : checkR2Fast28Range 23446 23458 13505 13667 = true := by decide +kernel
private theorem c2_23446_p5_13667_13829 : checkR2Fast28Range 23446 23458 13667 13829 = true := by decide +kernel
private theorem c2_23446_p5_13829_13991 : checkR2Fast28Range 23446 23458 13829 13991 = true := by decide +kernel
private theorem c2_23446_p5_13991_14153 : checkR2Fast28Range 23446 23458 13991 14153 = true := by decide +kernel
private theorem c2_23446_p5_14153_14315 : checkR2Fast28Range 23446 23458 14153 14315 = true := by decide +kernel
private theorem c2_23446_p5_14315_14477 : checkR2Fast28Range 23446 23458 14315 14477 = true := by decide +kernel
private theorem c2_23446_p5_14477_14639 : checkR2Fast28Range 23446 23458 14477 14639 = true := by decide +kernel
private theorem c2_23446_p5_14639_14654 : checkR2Fast28Range 23446 23458 14639 14654 = true := by decide +kernel
theorem cert_r2_23446_p5 : CertRange2 23446 23458 11723 14654 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_11723_11885) (CertRange2.leaf c2_23446_p5_11885_12047)) (CertRange2.join (CertRange2.leaf c2_23446_p5_12047_12209) (CertRange2.leaf c2_23446_p5_12209_12371))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_12371_12533) (CertRange2.leaf c2_23446_p5_12533_12695)) (CertRange2.join (CertRange2.leaf c2_23446_p5_12695_12857) (CertRange2.join (CertRange2.leaf c2_23446_p5_12857_13019) (CertRange2.leaf c2_23446_p5_13019_13181))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_13181_13343) (CertRange2.leaf c2_23446_p5_13343_13505)) (CertRange2.join (CertRange2.leaf c2_23446_p5_13505_13667) (CertRange2.join (CertRange2.leaf c2_23446_p5_13667_13829) (CertRange2.leaf c2_23446_p5_13829_13991)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_13991_14153) (CertRange2.leaf c2_23446_p5_14153_14315)) (CertRange2.join (CertRange2.leaf c2_23446_p5_14315_14477) (CertRange2.join (CertRange2.leaf c2_23446_p5_14477_14639) (CertRange2.leaf c2_23446_p5_14639_14654))))))

end Collatz.RiseCapsShort.ChainB082
