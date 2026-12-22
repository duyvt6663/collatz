import Collatz.RiseCapsShort.ChainC087

/-!
# Zero-Mathlib Kernel Certificate `ChainC088` (R2 (23446,23458) part 8/11 (2132 steps))
-/

namespace Collatz.RiseCapsShort.ChainC088

open Collatz.RiseCapsKernel

private theorem c2_23446_p8_14920_15082 : checkR2Fast28Range 23446 23458 14920 15082 = true := by decide +kernel
private theorem c2_23446_p8_15082_15244 : checkR2Fast28Range 23446 23458 15082 15244 = true := by decide +kernel
private theorem c2_23446_p8_15244_15406 : checkR2Fast28Range 23446 23458 15244 15406 = true := by decide +kernel
private theorem c2_23446_p8_15406_15568 : checkR2Fast28Range 23446 23458 15406 15568 = true := by decide +kernel
private theorem c2_23446_p8_15568_15730 : checkR2Fast28Range 23446 23458 15568 15730 = true := by decide +kernel
private theorem c2_23446_p8_15730_15892 : checkR2Fast28Range 23446 23458 15730 15892 = true := by decide +kernel
private theorem c2_23446_p8_15892_16054 : checkR2Fast28Range 23446 23458 15892 16054 = true := by decide +kernel
private theorem c2_23446_p8_16054_16216 : checkR2Fast28Range 23446 23458 16054 16216 = true := by decide +kernel
private theorem c2_23446_p8_16216_16378 : checkR2Fast28Range 23446 23458 16216 16378 = true := by decide +kernel
private theorem c2_23446_p8_16378_16540 : checkR2Fast28Range 23446 23458 16378 16540 = true := by decide +kernel
private theorem c2_23446_p8_16540_16702 : checkR2Fast28Range 23446 23458 16540 16702 = true := by decide +kernel
private theorem c2_23446_p8_16702_16864 : checkR2Fast28Range 23446 23458 16702 16864 = true := by decide +kernel
private theorem c2_23446_p8_16864_17026 : checkR2Fast28Range 23446 23458 16864 17026 = true := by decide +kernel
private theorem c2_23446_p8_17026_17052 : checkR2Fast28Range 23446 23458 17026 17052 = true := by decide +kernel
theorem cert_r2_23446_p8 : CertRange2 23446 23458 14920 17052 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_14920_15082) (CertRange2.join (CertRange2.leaf c2_23446_p8_15082_15244) (CertRange2.leaf c2_23446_p8_15244_15406))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_15406_15568) (CertRange2.leaf c2_23446_p8_15568_15730)) (CertRange2.join (CertRange2.leaf c2_23446_p8_15730_15892) (CertRange2.leaf c2_23446_p8_15892_16054)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_16054_16216) (CertRange2.join (CertRange2.leaf c2_23446_p8_16216_16378) (CertRange2.leaf c2_23446_p8_16378_16540))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_16540_16702) (CertRange2.leaf c2_23446_p8_16702_16864)) (CertRange2.join (CertRange2.leaf c2_23446_p8_16864_17026) (CertRange2.leaf c2_23446_p8_17026_17052)))))

end Collatz.RiseCapsShort.ChainC088
