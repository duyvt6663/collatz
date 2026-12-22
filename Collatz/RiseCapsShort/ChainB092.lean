import Collatz.RiseCapsShort.ChainB091

/-!
# Zero-Mathlib Kernel Certificate `ChainB092` (R2 (6978,6997) part 3/3 (2326 steps))
-/

namespace Collatz.RiseCapsShort.ChainB092

open Collatz.RiseCapsKernel

private theorem c2_6978_p3_4652_4952 : checkR2Fast28Range 6978 6997 4652 4952 = true := by decide +kernel
private theorem c2_6978_p3_4952_5252 : checkR2Fast28Range 6978 6997 4952 5252 = true := by decide +kernel
private theorem c2_6978_p3_5252_5552 : checkR2Fast28Range 6978 6997 5252 5552 = true := by decide +kernel
private theorem c2_6978_p3_5552_5852 : checkR2Fast28Range 6978 6997 5552 5852 = true := by decide +kernel
private theorem c2_6978_p3_5852_6152 : checkR2Fast28Range 6978 6997 5852 6152 = true := by decide +kernel
private theorem c2_6978_p3_6152_6452 : checkR2Fast28Range 6978 6997 6152 6452 = true := by decide +kernel
private theorem c2_6978_p3_6452_6752 : checkR2Fast28Range 6978 6997 6452 6752 = true := by decide +kernel
private theorem c2_6978_p3_6752_6978 : checkR2Fast28Range 6978 6997 6752 6978 = true := by decide +kernel
theorem cert_r2_6978_p3 : CertRange2 6978 6997 4652 6978 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p3_4652_4952) (CertRange2.leaf c2_6978_p3_4952_5252)) (CertRange2.join (CertRange2.leaf c2_6978_p3_5252_5552) (CertRange2.leaf c2_6978_p3_5552_5852))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_6978_p3_5852_6152) (CertRange2.leaf c2_6978_p3_6152_6452)) (CertRange2.join (CertRange2.leaf c2_6978_p3_6452_6752) (CertRange2.leaf c2_6978_p3_6752_6978))))

end Collatz.RiseCapsShort.ChainB092
