import Collatz.RiseCapsShort.ChainB094

/-!
# Zero-Mathlib Kernel Certificate `ChainB095` (R2 (37763,37775) part 13/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainB095

open Collatz.RiseCapsKernel

private theorem c2_37763_p13_25175_25275 : checkR2Fast28Range 37763 37775 25175 25275 = true := by decide +kernel
private theorem c2_37763_p13_25275_25375 : checkR2Fast28Range 37763 37775 25275 25375 = true := by decide +kernel
private theorem c2_37763_p13_25375_25475 : checkR2Fast28Range 37763 37775 25375 25475 = true := by decide +kernel
private theorem c2_37763_p13_25475_25575 : checkR2Fast28Range 37763 37775 25475 25575 = true := by decide +kernel
private theorem c2_37763_p13_25575_25675 : checkR2Fast28Range 37763 37775 25575 25675 = true := by decide +kernel
private theorem c2_37763_p13_25675_25775 : checkR2Fast28Range 37763 37775 25675 25775 = true := by decide +kernel
private theorem c2_37763_p13_25775_25875 : checkR2Fast28Range 37763 37775 25775 25875 = true := by decide +kernel
private theorem c2_37763_p13_25875_25975 : checkR2Fast28Range 37763 37775 25875 25975 = true := by decide +kernel
private theorem c2_37763_p13_25975_26075 : checkR2Fast28Range 37763 37775 25975 26075 = true := by decide +kernel
private theorem c2_37763_p13_26075_26175 : checkR2Fast28Range 37763 37775 26075 26175 = true := by decide +kernel
private theorem c2_37763_p13_26175_26275 : checkR2Fast28Range 37763 37775 26175 26275 = true := by decide +kernel
private theorem c2_37763_p13_26275_26375 : checkR2Fast28Range 37763 37775 26275 26375 = true := by decide +kernel
private theorem c2_37763_p13_26375_26475 : checkR2Fast28Range 37763 37775 26375 26475 = true := by decide +kernel
private theorem c2_37763_p13_26475_26575 : checkR2Fast28Range 37763 37775 26475 26575 = true := by decide +kernel
private theorem c2_37763_p13_26575_26675 : checkR2Fast28Range 37763 37775 26575 26675 = true := by decide +kernel
private theorem c2_37763_p13_26675_26775 : checkR2Fast28Range 37763 37775 26675 26775 = true := by decide +kernel
private theorem c2_37763_p13_26775_26875 : checkR2Fast28Range 37763 37775 26775 26875 = true := by decide +kernel
private theorem c2_37763_p13_26875_26975 : checkR2Fast28Range 37763 37775 26875 26975 = true := by decide +kernel
private theorem c2_37763_p13_26975_27075 : checkR2Fast28Range 37763 37775 26975 27075 = true := by decide +kernel
private theorem c2_37763_p13_27075_27175 : checkR2Fast28Range 37763 37775 27075 27175 = true := by decide +kernel
private theorem c2_37763_p13_27175_27273 : checkR2Fast28Range 37763 37775 27175 27273 = true := by decide +kernel
theorem cert_r2_37763_p13 : CertRange2 37763 37775 25175 27273 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p13_25175_25275) (CertRange2.leaf c2_37763_p13_25275_25375)) (CertRange2.join (CertRange2.leaf c2_37763_p13_25375_25475) (CertRange2.join (CertRange2.leaf c2_37763_p13_25475_25575) (CertRange2.leaf c2_37763_p13_25575_25675)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p13_25675_25775) (CertRange2.leaf c2_37763_p13_25775_25875)) (CertRange2.join (CertRange2.leaf c2_37763_p13_25875_25975) (CertRange2.join (CertRange2.leaf c2_37763_p13_25975_26075) (CertRange2.leaf c2_37763_p13_26075_26175))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p13_26175_26275) (CertRange2.leaf c2_37763_p13_26275_26375)) (CertRange2.join (CertRange2.leaf c2_37763_p13_26375_26475) (CertRange2.join (CertRange2.leaf c2_37763_p13_26475_26575) (CertRange2.leaf c2_37763_p13_26575_26675)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p13_26675_26775) (CertRange2.join (CertRange2.leaf c2_37763_p13_26775_26875) (CertRange2.leaf c2_37763_p13_26875_26975))) (CertRange2.join (CertRange2.leaf c2_37763_p13_26975_27075) (CertRange2.join (CertRange2.leaf c2_37763_p13_27075_27175) (CertRange2.leaf c2_37763_p13_27175_27273))))))

end Collatz.RiseCapsShort.ChainB095
