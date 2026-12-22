import Collatz.RiseCapsShort.ChainB091

/-!
# Zero-Mathlib Kernel Certificate `ChainB092` (R2 (37763,37775) part 3/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainB092

open Collatz.RiseCapsKernel

private theorem c2_37763_p3_4196_4296 : checkR2Fast28Range 37763 37775 4196 4296 = true := by decide +kernel
private theorem c2_37763_p3_4296_4396 : checkR2Fast28Range 37763 37775 4296 4396 = true := by decide +kernel
private theorem c2_37763_p3_4396_4496 : checkR2Fast28Range 37763 37775 4396 4496 = true := by decide +kernel
private theorem c2_37763_p3_4496_4596 : checkR2Fast28Range 37763 37775 4496 4596 = true := by decide +kernel
private theorem c2_37763_p3_4596_4696 : checkR2Fast28Range 37763 37775 4596 4696 = true := by decide +kernel
private theorem c2_37763_p3_4696_4796 : checkR2Fast28Range 37763 37775 4696 4796 = true := by decide +kernel
private theorem c2_37763_p3_4796_4896 : checkR2Fast28Range 37763 37775 4796 4896 = true := by decide +kernel
private theorem c2_37763_p3_4896_4996 : checkR2Fast28Range 37763 37775 4896 4996 = true := by decide +kernel
private theorem c2_37763_p3_4996_5096 : checkR2Fast28Range 37763 37775 4996 5096 = true := by decide +kernel
private theorem c2_37763_p3_5096_5196 : checkR2Fast28Range 37763 37775 5096 5196 = true := by decide +kernel
private theorem c2_37763_p3_5196_5296 : checkR2Fast28Range 37763 37775 5196 5296 = true := by decide +kernel
private theorem c2_37763_p3_5296_5396 : checkR2Fast28Range 37763 37775 5296 5396 = true := by decide +kernel
private theorem c2_37763_p3_5396_5496 : checkR2Fast28Range 37763 37775 5396 5496 = true := by decide +kernel
private theorem c2_37763_p3_5496_5596 : checkR2Fast28Range 37763 37775 5496 5596 = true := by decide +kernel
private theorem c2_37763_p3_5596_5696 : checkR2Fast28Range 37763 37775 5596 5696 = true := by decide +kernel
private theorem c2_37763_p3_5696_5796 : checkR2Fast28Range 37763 37775 5696 5796 = true := by decide +kernel
private theorem c2_37763_p3_5796_5896 : checkR2Fast28Range 37763 37775 5796 5896 = true := by decide +kernel
private theorem c2_37763_p3_5896_5996 : checkR2Fast28Range 37763 37775 5896 5996 = true := by decide +kernel
private theorem c2_37763_p3_5996_6096 : checkR2Fast28Range 37763 37775 5996 6096 = true := by decide +kernel
private theorem c2_37763_p3_6096_6196 : checkR2Fast28Range 37763 37775 6096 6196 = true := by decide +kernel
private theorem c2_37763_p3_6196_6294 : checkR2Fast28Range 37763 37775 6196 6294 = true := by decide +kernel
theorem cert_r2_37763_p3 : CertRange2 37763 37775 4196 6294 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p3_4196_4296) (CertRange2.leaf c2_37763_p3_4296_4396)) (CertRange2.join (CertRange2.leaf c2_37763_p3_4396_4496) (CertRange2.join (CertRange2.leaf c2_37763_p3_4496_4596) (CertRange2.leaf c2_37763_p3_4596_4696)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p3_4696_4796) (CertRange2.leaf c2_37763_p3_4796_4896)) (CertRange2.join (CertRange2.leaf c2_37763_p3_4896_4996) (CertRange2.join (CertRange2.leaf c2_37763_p3_4996_5096) (CertRange2.leaf c2_37763_p3_5096_5196))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p3_5196_5296) (CertRange2.leaf c2_37763_p3_5296_5396)) (CertRange2.join (CertRange2.leaf c2_37763_p3_5396_5496) (CertRange2.join (CertRange2.leaf c2_37763_p3_5496_5596) (CertRange2.leaf c2_37763_p3_5596_5696)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p3_5696_5796) (CertRange2.join (CertRange2.leaf c2_37763_p3_5796_5896) (CertRange2.leaf c2_37763_p3_5896_5996))) (CertRange2.join (CertRange2.leaf c2_37763_p3_5996_6096) (CertRange2.join (CertRange2.leaf c2_37763_p3_6096_6196) (CertRange2.leaf c2_37763_p3_6196_6294))))))

end Collatz.RiseCapsShort.ChainB092
