import Collatz.RiseCapsShort.ChainC110

/-!
# Zero-Mathlib Kernel Certificate `ChainC111` (R2 (9040,9054) part 5/5 (1808 steps))
-/

namespace Collatz.RiseCapsShort.ChainC111

open Collatz.RiseCapsKernel

private theorem c2_9040_p5_7232_7532 : checkR2Fast28Range 9040 9054 7232 7532 = true := by decide +kernel
private theorem c2_9040_p5_7532_7832 : checkR2Fast28Range 9040 9054 7532 7832 = true := by decide +kernel
private theorem c2_9040_p5_7832_8132 : checkR2Fast28Range 9040 9054 7832 8132 = true := by decide +kernel
private theorem c2_9040_p5_8132_8432 : checkR2Fast28Range 9040 9054 8132 8432 = true := by decide +kernel
private theorem c2_9040_p5_8432_8732 : checkR2Fast28Range 9040 9054 8432 8732 = true := by decide +kernel
private theorem c2_9040_p5_8732_9032 : checkR2Fast28Range 9040 9054 8732 9032 = true := by decide +kernel
private theorem c2_9040_p5_9032_9040 : checkR2Fast28Range 9040 9054 9032 9040 = true := by decide +kernel
theorem cert_r2_9040_p5 : CertRange2 9040 9054 7232 9040 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p5_7232_7532) (CertRange2.join (CertRange2.leaf c2_9040_p5_7532_7832) (CertRange2.leaf c2_9040_p5_7832_8132))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p5_8132_8432) (CertRange2.leaf c2_9040_p5_8432_8732)) (CertRange2.join (CertRange2.leaf c2_9040_p5_8732_9032) (CertRange2.leaf c2_9040_p5_9032_9040))))

end Collatz.RiseCapsShort.ChainC111
