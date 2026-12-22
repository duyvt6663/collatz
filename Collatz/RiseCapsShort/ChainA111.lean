import Collatz.RiseCapsShort.ChainA110

/-!
# Zero-Mathlib Kernel Certificate `ChainA111` (R2 (9040,9054) part 4/5 (1808 steps))
-/

namespace Collatz.RiseCapsShort.ChainA111

open Collatz.RiseCapsKernel

private theorem c2_9040_p4_5424_5724 : checkR2Fast28Range 9040 9054 5424 5724 = true := by decide +kernel
private theorem c2_9040_p4_5724_6024 : checkR2Fast28Range 9040 9054 5724 6024 = true := by decide +kernel
private theorem c2_9040_p4_6024_6324 : checkR2Fast28Range 9040 9054 6024 6324 = true := by decide +kernel
private theorem c2_9040_p4_6324_6624 : checkR2Fast28Range 9040 9054 6324 6624 = true := by decide +kernel
private theorem c2_9040_p4_6624_6924 : checkR2Fast28Range 9040 9054 6624 6924 = true := by decide +kernel
private theorem c2_9040_p4_6924_7224 : checkR2Fast28Range 9040 9054 6924 7224 = true := by decide +kernel
private theorem c2_9040_p4_7224_7232 : checkR2Fast28Range 9040 9054 7224 7232 = true := by decide +kernel
theorem cert_r2_9040_p4 : CertRange2 9040 9054 5424 7232 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p4_5424_5724) (CertRange2.join (CertRange2.leaf c2_9040_p4_5724_6024) (CertRange2.leaf c2_9040_p4_6024_6324))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p4_6324_6624) (CertRange2.leaf c2_9040_p4_6624_6924)) (CertRange2.join (CertRange2.leaf c2_9040_p4_6924_7224) (CertRange2.leaf c2_9040_p4_7224_7232))))

end Collatz.RiseCapsShort.ChainA111
