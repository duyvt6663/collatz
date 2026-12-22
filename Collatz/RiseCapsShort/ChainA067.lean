import Collatz.RiseCapsShort.ChainA066

/-!
# Zero-Mathlib Kernel Certificate `ChainA067` (R2 (37763,37775) part 2/12 (3147 steps))
-/

namespace Collatz.RiseCapsShort.ChainA067

open Collatz.RiseCapsKernel

private theorem c2_37763_p2_3147_3247 : checkR2Fast28Range 37763 37775 3147 3247 = true := by decide +kernel
private theorem c2_37763_p2_3247_3347 : checkR2Fast28Range 37763 37775 3247 3347 = true := by decide +kernel
private theorem c2_37763_p2_3347_3447 : checkR2Fast28Range 37763 37775 3347 3447 = true := by decide +kernel
private theorem c2_37763_p2_3447_3547 : checkR2Fast28Range 37763 37775 3447 3547 = true := by decide +kernel
private theorem c2_37763_p2_3547_3647 : checkR2Fast28Range 37763 37775 3547 3647 = true := by decide +kernel
private theorem c2_37763_p2_3647_3747 : checkR2Fast28Range 37763 37775 3647 3747 = true := by decide +kernel
private theorem c2_37763_p2_3747_3847 : checkR2Fast28Range 37763 37775 3747 3847 = true := by decide +kernel
private theorem c2_37763_p2_3847_3947 : checkR2Fast28Range 37763 37775 3847 3947 = true := by decide +kernel
private theorem c2_37763_p2_3947_4047 : checkR2Fast28Range 37763 37775 3947 4047 = true := by decide +kernel
private theorem c2_37763_p2_4047_4147 : checkR2Fast28Range 37763 37775 4047 4147 = true := by decide +kernel
private theorem c2_37763_p2_4147_4247 : checkR2Fast28Range 37763 37775 4147 4247 = true := by decide +kernel
private theorem c2_37763_p2_4247_4347 : checkR2Fast28Range 37763 37775 4247 4347 = true := by decide +kernel
private theorem c2_37763_p2_4347_4447 : checkR2Fast28Range 37763 37775 4347 4447 = true := by decide +kernel
private theorem c2_37763_p2_4447_4547 : checkR2Fast28Range 37763 37775 4447 4547 = true := by decide +kernel
private theorem c2_37763_p2_4547_4647 : checkR2Fast28Range 37763 37775 4547 4647 = true := by decide +kernel
private theorem c2_37763_p2_4647_4747 : checkR2Fast28Range 37763 37775 4647 4747 = true := by decide +kernel
private theorem c2_37763_p2_4747_4847 : checkR2Fast28Range 37763 37775 4747 4847 = true := by decide +kernel
private theorem c2_37763_p2_4847_4947 : checkR2Fast28Range 37763 37775 4847 4947 = true := by decide +kernel
private theorem c2_37763_p2_4947_5047 : checkR2Fast28Range 37763 37775 4947 5047 = true := by decide +kernel
private theorem c2_37763_p2_5047_5147 : checkR2Fast28Range 37763 37775 5047 5147 = true := by decide +kernel
private theorem c2_37763_p2_5147_5247 : checkR2Fast28Range 37763 37775 5147 5247 = true := by decide +kernel
private theorem c2_37763_p2_5247_5347 : checkR2Fast28Range 37763 37775 5247 5347 = true := by decide +kernel
private theorem c2_37763_p2_5347_5447 : checkR2Fast28Range 37763 37775 5347 5447 = true := by decide +kernel
private theorem c2_37763_p2_5447_5547 : checkR2Fast28Range 37763 37775 5447 5547 = true := by decide +kernel
private theorem c2_37763_p2_5547_5647 : checkR2Fast28Range 37763 37775 5547 5647 = true := by decide +kernel
private theorem c2_37763_p2_5647_5747 : checkR2Fast28Range 37763 37775 5647 5747 = true := by decide +kernel
private theorem c2_37763_p2_5747_5847 : checkR2Fast28Range 37763 37775 5747 5847 = true := by decide +kernel
private theorem c2_37763_p2_5847_5947 : checkR2Fast28Range 37763 37775 5847 5947 = true := by decide +kernel
private theorem c2_37763_p2_5947_6047 : checkR2Fast28Range 37763 37775 5947 6047 = true := by decide +kernel
private theorem c2_37763_p2_6047_6147 : checkR2Fast28Range 37763 37775 6047 6147 = true := by decide +kernel
private theorem c2_37763_p2_6147_6247 : checkR2Fast28Range 37763 37775 6147 6247 = true := by decide +kernel
private theorem c2_37763_p2_6247_6294 : checkR2Fast28Range 37763 37775 6247 6294 = true := by decide +kernel
theorem cert_r2_37763_p2 : CertRange2 37763 37775 3147 6294 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_3147_3247) (CertRange2.leaf c2_37763_p2_3247_3347)) (CertRange2.join (CertRange2.leaf c2_37763_p2_3347_3447) (CertRange2.leaf c2_37763_p2_3447_3547))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_3547_3647) (CertRange2.leaf c2_37763_p2_3647_3747)) (CertRange2.join (CertRange2.leaf c2_37763_p2_3747_3847) (CertRange2.leaf c2_37763_p2_3847_3947)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_3947_4047) (CertRange2.leaf c2_37763_p2_4047_4147)) (CertRange2.join (CertRange2.leaf c2_37763_p2_4147_4247) (CertRange2.leaf c2_37763_p2_4247_4347))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_4347_4447) (CertRange2.leaf c2_37763_p2_4447_4547)) (CertRange2.join (CertRange2.leaf c2_37763_p2_4547_4647) (CertRange2.leaf c2_37763_p2_4647_4747))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_4747_4847) (CertRange2.leaf c2_37763_p2_4847_4947)) (CertRange2.join (CertRange2.leaf c2_37763_p2_4947_5047) (CertRange2.leaf c2_37763_p2_5047_5147))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_5147_5247) (CertRange2.leaf c2_37763_p2_5247_5347)) (CertRange2.join (CertRange2.leaf c2_37763_p2_5347_5447) (CertRange2.leaf c2_37763_p2_5447_5547)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_5547_5647) (CertRange2.leaf c2_37763_p2_5647_5747)) (CertRange2.join (CertRange2.leaf c2_37763_p2_5747_5847) (CertRange2.leaf c2_37763_p2_5847_5947))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p2_5947_6047) (CertRange2.leaf c2_37763_p2_6047_6147)) (CertRange2.join (CertRange2.leaf c2_37763_p2_6147_6247) (CertRange2.leaf c2_37763_p2_6247_6294))))))

end Collatz.RiseCapsShort.ChainA067
