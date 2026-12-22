import Collatz.RiseCapsShort.ChainA069

/-!
# Zero-Mathlib Kernel Certificate `ChainA070` (R2 (37763,37775) part 9/12 (3147 steps))
-/

namespace Collatz.RiseCapsShort.ChainA070

open Collatz.RiseCapsKernel

private theorem c2_37763_p9_25175_25275 : checkR2Fast28Range 37763 37775 25175 25275 = true := by decide +kernel
private theorem c2_37763_p9_25275_25375 : checkR2Fast28Range 37763 37775 25275 25375 = true := by decide +kernel
private theorem c2_37763_p9_25375_25475 : checkR2Fast28Range 37763 37775 25375 25475 = true := by decide +kernel
private theorem c2_37763_p9_25475_25575 : checkR2Fast28Range 37763 37775 25475 25575 = true := by decide +kernel
private theorem c2_37763_p9_25575_25675 : checkR2Fast28Range 37763 37775 25575 25675 = true := by decide +kernel
private theorem c2_37763_p9_25675_25775 : checkR2Fast28Range 37763 37775 25675 25775 = true := by decide +kernel
private theorem c2_37763_p9_25775_25875 : checkR2Fast28Range 37763 37775 25775 25875 = true := by decide +kernel
private theorem c2_37763_p9_25875_25975 : checkR2Fast28Range 37763 37775 25875 25975 = true := by decide +kernel
private theorem c2_37763_p9_25975_26075 : checkR2Fast28Range 37763 37775 25975 26075 = true := by decide +kernel
private theorem c2_37763_p9_26075_26175 : checkR2Fast28Range 37763 37775 26075 26175 = true := by decide +kernel
private theorem c2_37763_p9_26175_26275 : checkR2Fast28Range 37763 37775 26175 26275 = true := by decide +kernel
private theorem c2_37763_p9_26275_26375 : checkR2Fast28Range 37763 37775 26275 26375 = true := by decide +kernel
private theorem c2_37763_p9_26375_26475 : checkR2Fast28Range 37763 37775 26375 26475 = true := by decide +kernel
private theorem c2_37763_p9_26475_26575 : checkR2Fast28Range 37763 37775 26475 26575 = true := by decide +kernel
private theorem c2_37763_p9_26575_26675 : checkR2Fast28Range 37763 37775 26575 26675 = true := by decide +kernel
private theorem c2_37763_p9_26675_26775 : checkR2Fast28Range 37763 37775 26675 26775 = true := by decide +kernel
private theorem c2_37763_p9_26775_26875 : checkR2Fast28Range 37763 37775 26775 26875 = true := by decide +kernel
private theorem c2_37763_p9_26875_26975 : checkR2Fast28Range 37763 37775 26875 26975 = true := by decide +kernel
private theorem c2_37763_p9_26975_27075 : checkR2Fast28Range 37763 37775 26975 27075 = true := by decide +kernel
private theorem c2_37763_p9_27075_27175 : checkR2Fast28Range 37763 37775 27075 27175 = true := by decide +kernel
private theorem c2_37763_p9_27175_27275 : checkR2Fast28Range 37763 37775 27175 27275 = true := by decide +kernel
private theorem c2_37763_p9_27275_27375 : checkR2Fast28Range 37763 37775 27275 27375 = true := by decide +kernel
private theorem c2_37763_p9_27375_27475 : checkR2Fast28Range 37763 37775 27375 27475 = true := by decide +kernel
private theorem c2_37763_p9_27475_27575 : checkR2Fast28Range 37763 37775 27475 27575 = true := by decide +kernel
private theorem c2_37763_p9_27575_27675 : checkR2Fast28Range 37763 37775 27575 27675 = true := by decide +kernel
private theorem c2_37763_p9_27675_27775 : checkR2Fast28Range 37763 37775 27675 27775 = true := by decide +kernel
private theorem c2_37763_p9_27775_27875 : checkR2Fast28Range 37763 37775 27775 27875 = true := by decide +kernel
private theorem c2_37763_p9_27875_27975 : checkR2Fast28Range 37763 37775 27875 27975 = true := by decide +kernel
private theorem c2_37763_p9_27975_28075 : checkR2Fast28Range 37763 37775 27975 28075 = true := by decide +kernel
private theorem c2_37763_p9_28075_28175 : checkR2Fast28Range 37763 37775 28075 28175 = true := by decide +kernel
private theorem c2_37763_p9_28175_28275 : checkR2Fast28Range 37763 37775 28175 28275 = true := by decide +kernel
private theorem c2_37763_p9_28275_28322 : checkR2Fast28Range 37763 37775 28275 28322 = true := by decide +kernel
theorem cert_r2_37763_p9 : CertRange2 37763 37775 25175 28322 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_25175_25275) (CertRange2.leaf c2_37763_p9_25275_25375)) (CertRange2.join (CertRange2.leaf c2_37763_p9_25375_25475) (CertRange2.leaf c2_37763_p9_25475_25575))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_25575_25675) (CertRange2.leaf c2_37763_p9_25675_25775)) (CertRange2.join (CertRange2.leaf c2_37763_p9_25775_25875) (CertRange2.leaf c2_37763_p9_25875_25975)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_25975_26075) (CertRange2.leaf c2_37763_p9_26075_26175)) (CertRange2.join (CertRange2.leaf c2_37763_p9_26175_26275) (CertRange2.leaf c2_37763_p9_26275_26375))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_26375_26475) (CertRange2.leaf c2_37763_p9_26475_26575)) (CertRange2.join (CertRange2.leaf c2_37763_p9_26575_26675) (CertRange2.leaf c2_37763_p9_26675_26775))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_26775_26875) (CertRange2.leaf c2_37763_p9_26875_26975)) (CertRange2.join (CertRange2.leaf c2_37763_p9_26975_27075) (CertRange2.leaf c2_37763_p9_27075_27175))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_27175_27275) (CertRange2.leaf c2_37763_p9_27275_27375)) (CertRange2.join (CertRange2.leaf c2_37763_p9_27375_27475) (CertRange2.leaf c2_37763_p9_27475_27575)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_27575_27675) (CertRange2.leaf c2_37763_p9_27675_27775)) (CertRange2.join (CertRange2.leaf c2_37763_p9_27775_27875) (CertRange2.leaf c2_37763_p9_27875_27975))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_27975_28075) (CertRange2.leaf c2_37763_p9_28075_28175)) (CertRange2.join (CertRange2.leaf c2_37763_p9_28175_28275) (CertRange2.leaf c2_37763_p9_28275_28322))))))

end Collatz.RiseCapsShort.ChainA070
