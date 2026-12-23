import Collatz.RiseCapsShort.ChainB099

/-!
# Zero-Mathlib Kernel Certificate `ChainB100` (R2 (24305,24328) part 7/12 (2026 steps))
-/

namespace Collatz.RiseCapsShort.ChainB100

open Collatz.RiseCapsKernel

private theorem c2_24305_p7_12152_12308 : checkR2Fast28Range 24305 24328 12152 12308 = true := by decide +kernel
private theorem c2_24305_p7_12308_12464 : checkR2Fast28Range 24305 24328 12308 12464 = true := by decide +kernel
private theorem c2_24305_p7_12464_12620 : checkR2Fast28Range 24305 24328 12464 12620 = true := by decide +kernel
private theorem c2_24305_p7_12620_12776 : checkR2Fast28Range 24305 24328 12620 12776 = true := by decide +kernel
private theorem c2_24305_p7_12776_12932 : checkR2Fast28Range 24305 24328 12776 12932 = true := by decide +kernel
private theorem c2_24305_p7_12932_13088 : checkR2Fast28Range 24305 24328 12932 13088 = true := by decide +kernel
private theorem c2_24305_p7_13088_13244 : checkR2Fast28Range 24305 24328 13088 13244 = true := by decide +kernel
private theorem c2_24305_p7_13244_13400 : checkR2Fast28Range 24305 24328 13244 13400 = true := by decide +kernel
private theorem c2_24305_p7_13400_13556 : checkR2Fast28Range 24305 24328 13400 13556 = true := by decide +kernel
private theorem c2_24305_p7_13556_13712 : checkR2Fast28Range 24305 24328 13556 13712 = true := by decide +kernel
private theorem c2_24305_p7_13712_13868 : checkR2Fast28Range 24305 24328 13712 13868 = true := by decide +kernel
private theorem c2_24305_p7_13868_14024 : checkR2Fast28Range 24305 24328 13868 14024 = true := by decide +kernel
private theorem c2_24305_p7_14024_14178 : checkR2Fast28Range 24305 24328 14024 14178 = true := by decide +kernel
theorem cert_r2_24305_p7 : CertRange2 24305 24328 12152 14178 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_12152_12308) (CertRange2.join (CertRange2.leaf c2_24305_p7_12308_12464) (CertRange2.leaf c2_24305_p7_12464_12620))) (CertRange2.join (CertRange2.leaf c2_24305_p7_12620_12776) (CertRange2.join (CertRange2.leaf c2_24305_p7_12776_12932) (CertRange2.leaf c2_24305_p7_12932_13088)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_13088_13244) (CertRange2.join (CertRange2.leaf c2_24305_p7_13244_13400) (CertRange2.leaf c2_24305_p7_13400_13556))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p7_13556_13712) (CertRange2.leaf c2_24305_p7_13712_13868)) (CertRange2.join (CertRange2.leaf c2_24305_p7_13868_14024) (CertRange2.leaf c2_24305_p7_14024_14178)))))

end Collatz.RiseCapsShort.ChainB100
