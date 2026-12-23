import Collatz.RiseCapsShort.ChainC097

/-!
# Zero-Mathlib Kernel Certificate `ChainC098` (R2 (14558,14573) part 7/7 (2080 steps))
-/

namespace Collatz.RiseCapsShort.ChainC098

open Collatz.RiseCapsKernel

private theorem c2_14558_p7_12478_12739 : checkR2Fast28Range 14558 14573 12478 12739 = true := by decide +kernel
private theorem c2_14558_p7_12739_13000 : checkR2Fast28Range 14558 14573 12739 13000 = true := by decide +kernel
private theorem c2_14558_p7_13000_13261 : checkR2Fast28Range 14558 14573 13000 13261 = true := by decide +kernel
private theorem c2_14558_p7_13261_13522 : checkR2Fast28Range 14558 14573 13261 13522 = true := by decide +kernel
private theorem c2_14558_p7_13522_13783 : checkR2Fast28Range 14558 14573 13522 13783 = true := by decide +kernel
private theorem c2_14558_p7_13783_14044 : checkR2Fast28Range 14558 14573 13783 14044 = true := by decide +kernel
private theorem c2_14558_p7_14044_14305 : checkR2Fast28Range 14558 14573 14044 14305 = true := by decide +kernel
private theorem c2_14558_p7_14305_14558 : checkR2Fast28Range 14558 14573 14305 14558 = true := by decide +kernel
theorem cert_r2_14558_p7 : CertRange2 14558 14573 12478 14558 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p7_12478_12739) (CertRange2.leaf c2_14558_p7_12739_13000)) (CertRange2.join (CertRange2.leaf c2_14558_p7_13000_13261) (CertRange2.leaf c2_14558_p7_13261_13522))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_14558_p7_13522_13783) (CertRange2.leaf c2_14558_p7_13783_14044)) (CertRange2.join (CertRange2.leaf c2_14558_p7_14044_14305) (CertRange2.leaf c2_14558_p7_14305_14558))))

end Collatz.RiseCapsShort.ChainC098
