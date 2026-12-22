import Collatz.RiseCapsShort.ChainB111

/-!
# Zero-Mathlib Kernel Certificate `ChainB112` (R2 (6978,6997) part 2/4 (1745 steps))
-/

namespace Collatz.RiseCapsShort.ChainB112

open Collatz.RiseCapsKernel

private theorem c2_6978_p2_1744_2044 : checkR2Fast28Range 6978 6997 1744 2044 = true := by decide +kernel
private theorem c2_6978_p2_2044_2344 : checkR2Fast28Range 6978 6997 2044 2344 = true := by decide +kernel
private theorem c2_6978_p2_2344_2644 : checkR2Fast28Range 6978 6997 2344 2644 = true := by decide +kernel
private theorem c2_6978_p2_2644_2944 : checkR2Fast28Range 6978 6997 2644 2944 = true := by decide +kernel
private theorem c2_6978_p2_2944_3244 : checkR2Fast28Range 6978 6997 2944 3244 = true := by decide +kernel
private theorem c2_6978_p2_3244_3489 : checkR2Fast28Range 6978 6997 3244 3489 = true := by decide +kernel
theorem cert_r2_6978_p2 : CertRange2 6978 6997 1744 3489 :=
  (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p2_1744_2044) (CertRange2.join (CertRange2.leaf c2_6978_p2_2044_2344) (CertRange2.leaf c2_6978_p2_2344_2644))) (CertRange2.join (CertRange2.leaf c2_6978_p2_2644_2944) (CertRange2.join (CertRange2.leaf c2_6978_p2_2944_3244) (CertRange2.leaf c2_6978_p2_3244_3489))))

end Collatz.RiseCapsShort.ChainB112
