import Collatz.RiseCapsShort.ChainA095

/-!
# Zero-Mathlib Kernel Certificate `ChainA096` (R2 (37763,37775) part 17/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainA096

open Collatz.RiseCapsKernel

private theorem c2_37763_p17_33567_33667 : checkR2Fast28Range 37763 37775 33567 33667 = true := by decide +kernel
private theorem c2_37763_p17_33667_33767 : checkR2Fast28Range 37763 37775 33667 33767 = true := by decide +kernel
private theorem c2_37763_p17_33767_33867 : checkR2Fast28Range 37763 37775 33767 33867 = true := by decide +kernel
private theorem c2_37763_p17_33867_33967 : checkR2Fast28Range 37763 37775 33867 33967 = true := by decide +kernel
private theorem c2_37763_p17_33967_34067 : checkR2Fast28Range 37763 37775 33967 34067 = true := by decide +kernel
private theorem c2_37763_p17_34067_34167 : checkR2Fast28Range 37763 37775 34067 34167 = true := by decide +kernel
private theorem c2_37763_p17_34167_34267 : checkR2Fast28Range 37763 37775 34167 34267 = true := by decide +kernel
private theorem c2_37763_p17_34267_34367 : checkR2Fast28Range 37763 37775 34267 34367 = true := by decide +kernel
private theorem c2_37763_p17_34367_34467 : checkR2Fast28Range 37763 37775 34367 34467 = true := by decide +kernel
private theorem c2_37763_p17_34467_34567 : checkR2Fast28Range 37763 37775 34467 34567 = true := by decide +kernel
private theorem c2_37763_p17_34567_34667 : checkR2Fast28Range 37763 37775 34567 34667 = true := by decide +kernel
private theorem c2_37763_p17_34667_34767 : checkR2Fast28Range 37763 37775 34667 34767 = true := by decide +kernel
private theorem c2_37763_p17_34767_34867 : checkR2Fast28Range 37763 37775 34767 34867 = true := by decide +kernel
private theorem c2_37763_p17_34867_34967 : checkR2Fast28Range 37763 37775 34867 34967 = true := by decide +kernel
private theorem c2_37763_p17_34967_35067 : checkR2Fast28Range 37763 37775 34967 35067 = true := by decide +kernel
private theorem c2_37763_p17_35067_35167 : checkR2Fast28Range 37763 37775 35067 35167 = true := by decide +kernel
private theorem c2_37763_p17_35167_35267 : checkR2Fast28Range 37763 37775 35167 35267 = true := by decide +kernel
private theorem c2_37763_p17_35267_35367 : checkR2Fast28Range 37763 37775 35267 35367 = true := by decide +kernel
private theorem c2_37763_p17_35367_35467 : checkR2Fast28Range 37763 37775 35367 35467 = true := by decide +kernel
private theorem c2_37763_p17_35467_35567 : checkR2Fast28Range 37763 37775 35467 35567 = true := by decide +kernel
private theorem c2_37763_p17_35567_35665 : checkR2Fast28Range 37763 37775 35567 35665 = true := by decide +kernel
theorem cert_r2_37763_p17 : CertRange2 37763 37775 33567 35665 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p17_33567_33667) (CertRange2.leaf c2_37763_p17_33667_33767)) (CertRange2.join (CertRange2.leaf c2_37763_p17_33767_33867) (CertRange2.join (CertRange2.leaf c2_37763_p17_33867_33967) (CertRange2.leaf c2_37763_p17_33967_34067)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p17_34067_34167) (CertRange2.leaf c2_37763_p17_34167_34267)) (CertRange2.join (CertRange2.leaf c2_37763_p17_34267_34367) (CertRange2.join (CertRange2.leaf c2_37763_p17_34367_34467) (CertRange2.leaf c2_37763_p17_34467_34567))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p17_34567_34667) (CertRange2.leaf c2_37763_p17_34667_34767)) (CertRange2.join (CertRange2.leaf c2_37763_p17_34767_34867) (CertRange2.join (CertRange2.leaf c2_37763_p17_34867_34967) (CertRange2.leaf c2_37763_p17_34967_35067)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p17_35067_35167) (CertRange2.join (CertRange2.leaf c2_37763_p17_35167_35267) (CertRange2.leaf c2_37763_p17_35267_35367))) (CertRange2.join (CertRange2.leaf c2_37763_p17_35367_35467) (CertRange2.join (CertRange2.leaf c2_37763_p17_35467_35567) (CertRange2.leaf c2_37763_p17_35567_35665))))))

end Collatz.RiseCapsShort.ChainA096
