import Collatz.RiseCapsShort.ChainA094

/-!
# Zero-Mathlib Kernel Certificate `ChainA095` (R2 (37763,37775) part 14/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainA095

open Collatz.RiseCapsKernel

private theorem c2_37763_p14_27273_27373 : checkR2Fast28Range 37763 37775 27273 27373 = true := by decide +kernel
private theorem c2_37763_p14_27373_27473 : checkR2Fast28Range 37763 37775 27373 27473 = true := by decide +kernel
private theorem c2_37763_p14_27473_27573 : checkR2Fast28Range 37763 37775 27473 27573 = true := by decide +kernel
private theorem c2_37763_p14_27573_27673 : checkR2Fast28Range 37763 37775 27573 27673 = true := by decide +kernel
private theorem c2_37763_p14_27673_27773 : checkR2Fast28Range 37763 37775 27673 27773 = true := by decide +kernel
private theorem c2_37763_p14_27773_27873 : checkR2Fast28Range 37763 37775 27773 27873 = true := by decide +kernel
private theorem c2_37763_p14_27873_27973 : checkR2Fast28Range 37763 37775 27873 27973 = true := by decide +kernel
private theorem c2_37763_p14_27973_28073 : checkR2Fast28Range 37763 37775 27973 28073 = true := by decide +kernel
private theorem c2_37763_p14_28073_28173 : checkR2Fast28Range 37763 37775 28073 28173 = true := by decide +kernel
private theorem c2_37763_p14_28173_28273 : checkR2Fast28Range 37763 37775 28173 28273 = true := by decide +kernel
private theorem c2_37763_p14_28273_28373 : checkR2Fast28Range 37763 37775 28273 28373 = true := by decide +kernel
private theorem c2_37763_p14_28373_28473 : checkR2Fast28Range 37763 37775 28373 28473 = true := by decide +kernel
private theorem c2_37763_p14_28473_28573 : checkR2Fast28Range 37763 37775 28473 28573 = true := by decide +kernel
private theorem c2_37763_p14_28573_28673 : checkR2Fast28Range 37763 37775 28573 28673 = true := by decide +kernel
private theorem c2_37763_p14_28673_28773 : checkR2Fast28Range 37763 37775 28673 28773 = true := by decide +kernel
private theorem c2_37763_p14_28773_28873 : checkR2Fast28Range 37763 37775 28773 28873 = true := by decide +kernel
private theorem c2_37763_p14_28873_28973 : checkR2Fast28Range 37763 37775 28873 28973 = true := by decide +kernel
private theorem c2_37763_p14_28973_29073 : checkR2Fast28Range 37763 37775 28973 29073 = true := by decide +kernel
private theorem c2_37763_p14_29073_29173 : checkR2Fast28Range 37763 37775 29073 29173 = true := by decide +kernel
private theorem c2_37763_p14_29173_29273 : checkR2Fast28Range 37763 37775 29173 29273 = true := by decide +kernel
private theorem c2_37763_p14_29273_29371 : checkR2Fast28Range 37763 37775 29273 29371 = true := by decide +kernel
theorem cert_r2_37763_p14 : CertRange2 37763 37775 27273 29371 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p14_27273_27373) (CertRange2.leaf c2_37763_p14_27373_27473)) (CertRange2.join (CertRange2.leaf c2_37763_p14_27473_27573) (CertRange2.join (CertRange2.leaf c2_37763_p14_27573_27673) (CertRange2.leaf c2_37763_p14_27673_27773)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p14_27773_27873) (CertRange2.leaf c2_37763_p14_27873_27973)) (CertRange2.join (CertRange2.leaf c2_37763_p14_27973_28073) (CertRange2.join (CertRange2.leaf c2_37763_p14_28073_28173) (CertRange2.leaf c2_37763_p14_28173_28273))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p14_28273_28373) (CertRange2.leaf c2_37763_p14_28373_28473)) (CertRange2.join (CertRange2.leaf c2_37763_p14_28473_28573) (CertRange2.join (CertRange2.leaf c2_37763_p14_28573_28673) (CertRange2.leaf c2_37763_p14_28673_28773)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p14_28773_28873) (CertRange2.join (CertRange2.leaf c2_37763_p14_28873_28973) (CertRange2.leaf c2_37763_p14_28973_29073))) (CertRange2.join (CertRange2.leaf c2_37763_p14_29073_29173) (CertRange2.join (CertRange2.leaf c2_37763_p14_29173_29273) (CertRange2.leaf c2_37763_p14_29273_29371))))))

end Collatz.RiseCapsShort.ChainA095
