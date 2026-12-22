import Collatz.RiseCapsShort.ChainB071

/-!
# Zero-Mathlib Kernel Certificate `ChainB072` (R2 (24305,24328) part 5/8 (3039 steps))
-/

namespace Collatz.RiseCapsShort.ChainB072

open Collatz.RiseCapsKernel

private theorem c2_24305_p5_12152_12308 : checkR2Fast28Range 24305 24328 12152 12308 = true := by decide +kernel
private theorem c2_24305_p5_12308_12464 : checkR2Fast28Range 24305 24328 12308 12464 = true := by decide +kernel
private theorem c2_24305_p5_12464_12620 : checkR2Fast28Range 24305 24328 12464 12620 = true := by decide +kernel
private theorem c2_24305_p5_12620_12776 : checkR2Fast28Range 24305 24328 12620 12776 = true := by decide +kernel
private theorem c2_24305_p5_12776_12932 : checkR2Fast28Range 24305 24328 12776 12932 = true := by decide +kernel
private theorem c2_24305_p5_12932_13088 : checkR2Fast28Range 24305 24328 12932 13088 = true := by decide +kernel
private theorem c2_24305_p5_13088_13244 : checkR2Fast28Range 24305 24328 13088 13244 = true := by decide +kernel
private theorem c2_24305_p5_13244_13400 : checkR2Fast28Range 24305 24328 13244 13400 = true := by decide +kernel
private theorem c2_24305_p5_13400_13556 : checkR2Fast28Range 24305 24328 13400 13556 = true := by decide +kernel
private theorem c2_24305_p5_13556_13712 : checkR2Fast28Range 24305 24328 13556 13712 = true := by decide +kernel
private theorem c2_24305_p5_13712_13868 : checkR2Fast28Range 24305 24328 13712 13868 = true := by decide +kernel
private theorem c2_24305_p5_13868_14024 : checkR2Fast28Range 24305 24328 13868 14024 = true := by decide +kernel
private theorem c2_24305_p5_14024_14180 : checkR2Fast28Range 24305 24328 14024 14180 = true := by decide +kernel
private theorem c2_24305_p5_14180_14336 : checkR2Fast28Range 24305 24328 14180 14336 = true := by decide +kernel
private theorem c2_24305_p5_14336_14492 : checkR2Fast28Range 24305 24328 14336 14492 = true := by decide +kernel
private theorem c2_24305_p5_14492_14648 : checkR2Fast28Range 24305 24328 14492 14648 = true := by decide +kernel
private theorem c2_24305_p5_14648_14804 : checkR2Fast28Range 24305 24328 14648 14804 = true := by decide +kernel
private theorem c2_24305_p5_14804_14960 : checkR2Fast28Range 24305 24328 14804 14960 = true := by decide +kernel
private theorem c2_24305_p5_14960_15116 : checkR2Fast28Range 24305 24328 14960 15116 = true := by decide +kernel
private theorem c2_24305_p5_15116_15191 : checkR2Fast28Range 24305 24328 15116 15191 = true := by decide +kernel
theorem cert_r2_24305_p5 : CertRange2 24305 24328 12152 15191 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_12152_12308) (CertRange2.leaf c2_24305_p5_12308_12464)) (CertRange2.join (CertRange2.leaf c2_24305_p5_12464_12620) (CertRange2.join (CertRange2.leaf c2_24305_p5_12620_12776) (CertRange2.leaf c2_24305_p5_12776_12932)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_12932_13088) (CertRange2.leaf c2_24305_p5_13088_13244)) (CertRange2.join (CertRange2.leaf c2_24305_p5_13244_13400) (CertRange2.join (CertRange2.leaf c2_24305_p5_13400_13556) (CertRange2.leaf c2_24305_p5_13556_13712))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_13712_13868) (CertRange2.leaf c2_24305_p5_13868_14024)) (CertRange2.join (CertRange2.leaf c2_24305_p5_14024_14180) (CertRange2.join (CertRange2.leaf c2_24305_p5_14180_14336) (CertRange2.leaf c2_24305_p5_14336_14492)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p5_14492_14648) (CertRange2.leaf c2_24305_p5_14648_14804)) (CertRange2.join (CertRange2.leaf c2_24305_p5_14804_14960) (CertRange2.join (CertRange2.leaf c2_24305_p5_14960_15116) (CertRange2.leaf c2_24305_p5_15116_15191))))))

end Collatz.RiseCapsShort.ChainB072
