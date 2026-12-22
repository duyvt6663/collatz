import Collatz.RiseCapsShort.ChainA090

/-!
# Zero-Mathlib Kernel Certificate `ChainA091` (R2 (6978,6997) part 2/3 (2326 steps))
-/

namespace Collatz.RiseCapsShort.ChainA091

open Collatz.RiseCapsKernel

private theorem c2_6978_p2_2326_2626 : checkR2Fast28Range 6978 6997 2326 2626 = true := by decide +kernel
private theorem c2_6978_p2_2626_2926 : checkR2Fast28Range 6978 6997 2626 2926 = true := by decide +kernel
private theorem c2_6978_p2_2926_3226 : checkR2Fast28Range 6978 6997 2926 3226 = true := by decide +kernel
private theorem c2_6978_p2_3226_3526 : checkR2Fast28Range 6978 6997 3226 3526 = true := by decide +kernel
private theorem c2_6978_p2_3526_3826 : checkR2Fast28Range 6978 6997 3526 3826 = true := by decide +kernel
private theorem c2_6978_p2_3826_4126 : checkR2Fast28Range 6978 6997 3826 4126 = true := by decide +kernel
private theorem c2_6978_p2_4126_4426 : checkR2Fast28Range 6978 6997 4126 4426 = true := by decide +kernel
private theorem c2_6978_p2_4426_4652 : checkR2Fast28Range 6978 6997 4426 4652 = true := by decide +kernel
theorem cert_r2_6978_p2 : CertRange2 6978 6997 2326 4652 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p2_2326_2626) (CertRange2.leaf c2_6978_p2_2626_2926)) (CertRange2.join (CertRange2.leaf c2_6978_p2_2926_3226) (CertRange2.leaf c2_6978_p2_3226_3526))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p2_3526_3826) (CertRange2.leaf c2_6978_p2_3826_4126)) (CertRange2.join (CertRange2.leaf c2_6978_p2_4126_4426) (CertRange2.leaf c2_6978_p2_4426_4652))))

end Collatz.RiseCapsShort.ChainA091
