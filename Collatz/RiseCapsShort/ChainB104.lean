import Collatz.RiseCapsShort.ChainB103

/-!
# Zero-Mathlib Kernel Certificate `ChainB104` (R2 (17985,18007) part 8/9 (1999 steps))
-/

namespace Collatz.RiseCapsShort.ChainB104

open Collatz.RiseCapsKernel

private theorem c2_17985_p8_13988_14199 : checkR2Fast28Range 17985 18007 13988 14199 = true := by decide +kernel
private theorem c2_17985_p8_14199_14410 : checkR2Fast28Range 17985 18007 14199 14410 = true := by decide +kernel
private theorem c2_17985_p8_14410_14621 : checkR2Fast28Range 17985 18007 14410 14621 = true := by decide +kernel
private theorem c2_17985_p8_14621_14832 : checkR2Fast28Range 17985 18007 14621 14832 = true := by decide +kernel
private theorem c2_17985_p8_14832_15043 : checkR2Fast28Range 17985 18007 14832 15043 = true := by decide +kernel
private theorem c2_17985_p8_15043_15254 : checkR2Fast28Range 17985 18007 15043 15254 = true := by decide +kernel
private theorem c2_17985_p8_15254_15465 : checkR2Fast28Range 17985 18007 15254 15465 = true := by decide +kernel
private theorem c2_17985_p8_15465_15676 : checkR2Fast28Range 17985 18007 15465 15676 = true := by decide +kernel
private theorem c2_17985_p8_15676_15887 : checkR2Fast28Range 17985 18007 15676 15887 = true := by decide +kernel
private theorem c2_17985_p8_15887_15987 : checkR2Fast28Range 17985 18007 15887 15987 = true := by decide +kernel
theorem cert_r2_17985_p8 : CertRange2 17985 18007 13988 15987 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p8_13988_14199) (CertRange2.leaf c2_17985_p8_14199_14410)) (CertRange2.join (CertRange2.leaf c2_17985_p8_14410_14621) (CertRange2.join (CertRange2.leaf c2_17985_p8_14621_14832) (CertRange2.leaf c2_17985_p8_14832_15043)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_17985_p8_15043_15254) (CertRange2.leaf c2_17985_p8_15254_15465)) (CertRange2.join (CertRange2.leaf c2_17985_p8_15465_15676) (CertRange2.join (CertRange2.leaf c2_17985_p8_15676_15887) (CertRange2.leaf c2_17985_p8_15887_15987)))))

end Collatz.RiseCapsShort.ChainB104
