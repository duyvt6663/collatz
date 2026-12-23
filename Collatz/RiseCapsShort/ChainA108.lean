import Collatz.RiseCapsShort.ChainA107

/-!
# Zero-Mathlib Kernel Certificate `ChainA108` (R2 (11665,11686) part 5/6 (1944 steps))
-/

namespace Collatz.RiseCapsShort.ChainA108

open Collatz.RiseCapsKernel

private theorem c2_11665_p5_7777_8077 : checkR2Fast28Range 11665 11686 7777 8077 = true := by decide +kernel
private theorem c2_11665_p5_8077_8377 : checkR2Fast28Range 11665 11686 8077 8377 = true := by decide +kernel
private theorem c2_11665_p5_8377_8677 : checkR2Fast28Range 11665 11686 8377 8677 = true := by decide +kernel
private theorem c2_11665_p5_8677_8977 : checkR2Fast28Range 11665 11686 8677 8977 = true := by decide +kernel
private theorem c2_11665_p5_8977_9277 : checkR2Fast28Range 11665 11686 8977 9277 = true := by decide +kernel
private theorem c2_11665_p5_9277_9577 : checkR2Fast28Range 11665 11686 9277 9577 = true := by decide +kernel
private theorem c2_11665_p5_9577_9721 : checkR2Fast28Range 11665 11686 9577 9721 = true := by decide +kernel
theorem cert_r2_11665_p5 : CertRange2 11665 11686 7777 9721 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p5_7777_8077) (CertRange2.join (CertRange2.leaf c2_11665_p5_8077_8377) (CertRange2.leaf c2_11665_p5_8377_8677))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p5_8677_8977) (CertRange2.leaf c2_11665_p5_8977_9277)) (CertRange2.join (CertRange2.leaf c2_11665_p5_9277_9577) (CertRange2.leaf c2_11665_p5_9577_9721))))

end Collatz.RiseCapsShort.ChainA108
