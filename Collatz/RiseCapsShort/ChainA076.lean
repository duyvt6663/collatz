import Collatz.RiseCapsShort.ChainA075

/-!
# Zero-Mathlib Kernel Certificate `ChainA076` (R2 (24305,24328) part 8/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainA076

open Collatz.RiseCapsKernel

private theorem c2_24305_p8_21267_21423 : checkR2Fast28Range 24305 24328 21267 21423 = true := by decide +kernel
private theorem c2_24305_p8_21423_21579 : checkR2Fast28Range 24305 24328 21423 21579 = true := by decide +kernel
private theorem c2_24305_p8_21579_21735 : checkR2Fast28Range 24305 24328 21579 21735 = true := by decide +kernel
private theorem c2_24305_p8_21735_21891 : checkR2Fast28Range 24305 24328 21735 21891 = true := by decide +kernel
private theorem c2_24305_p8_21891_22047 : checkR2Fast28Range 24305 24328 21891 22047 = true := by decide +kernel
private theorem c2_24305_p8_22047_22203 : checkR2Fast28Range 24305 24328 22047 22203 = true := by decide +kernel
private theorem c2_24305_p8_22203_22359 : checkR2Fast28Range 24305 24328 22203 22359 = true := by decide +kernel
private theorem c2_24305_p8_22359_22515 : checkR2Fast28Range 24305 24328 22359 22515 = true := by decide +kernel
private theorem c2_24305_p8_22515_22671 : checkR2Fast28Range 24305 24328 22515 22671 = true := by decide +kernel
private theorem c2_24305_p8_22671_22827 : checkR2Fast28Range 24305 24328 22671 22827 = true := by decide +kernel
private theorem c2_24305_p8_22827_22983 : checkR2Fast28Range 24305 24328 22827 22983 = true := by decide +kernel
private theorem c2_24305_p8_22983_23139 : checkR2Fast28Range 24305 24328 22983 23139 = true := by decide +kernel
private theorem c2_24305_p8_23139_23295 : checkR2Fast28Range 24305 24328 23139 23295 = true := by decide +kernel
private theorem c2_24305_p8_23295_23451 : checkR2Fast28Range 24305 24328 23295 23451 = true := by decide +kernel
private theorem c2_24305_p8_23451_23607 : checkR2Fast28Range 24305 24328 23451 23607 = true := by decide +kernel
private theorem c2_24305_p8_23607_23763 : checkR2Fast28Range 24305 24328 23607 23763 = true := by decide +kernel
private theorem c2_24305_p8_23763_23919 : checkR2Fast28Range 24305 24328 23763 23919 = true := by decide +kernel
private theorem c2_24305_p8_23919_24075 : checkR2Fast28Range 24305 24328 23919 24075 = true := by decide +kernel
private theorem c2_24305_p8_24075_24231 : checkR2Fast28Range 24305 24328 24075 24231 = true := by decide +kernel
private theorem c2_24305_p8_24231_24305 : checkR2Fast28Range 24305 24328 24231 24305 = true := by decide +kernel
theorem cert_r2_24305_p8 : CertRange2 24305 24328 21267 24305 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_21267_21423) (CertRange2.leaf c2_24305_p8_21423_21579)) (CertRange2.join (CertRange2.leaf c2_24305_p8_21579_21735) (CertRange2.join (CertRange2.leaf c2_24305_p8_21735_21891) (CertRange2.leaf c2_24305_p8_21891_22047)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_22047_22203) (CertRange2.leaf c2_24305_p8_22203_22359)) (CertRange2.join (CertRange2.leaf c2_24305_p8_22359_22515) (CertRange2.join (CertRange2.leaf c2_24305_p8_22515_22671) (CertRange2.leaf c2_24305_p8_22671_22827))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_22827_22983) (CertRange2.leaf c2_24305_p8_22983_23139)) (CertRange2.join (CertRange2.leaf c2_24305_p8_23139_23295) (CertRange2.join (CertRange2.leaf c2_24305_p8_23295_23451) (CertRange2.leaf c2_24305_p8_23451_23607)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p8_23607_23763) (CertRange2.leaf c2_24305_p8_23763_23919)) (CertRange2.join (CertRange2.leaf c2_24305_p8_23919_24075) (CertRange2.join (CertRange2.leaf c2_24305_p8_24075_24231) (CertRange2.leaf c2_24305_p8_24231_24305))))))

end Collatz.RiseCapsShort.ChainA076
