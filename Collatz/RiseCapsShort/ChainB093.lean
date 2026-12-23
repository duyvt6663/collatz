import Collatz.RiseCapsShort.ChainB092

/-!
# Zero-Mathlib Kernel Certificate `ChainB093` (R2 (37763,37775) part 6/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainB093

open Collatz.RiseCapsKernel

private theorem c2_37763_p6_10490_10590 : checkR2Fast28Range 37763 37775 10490 10590 = true := by decide +kernel
private theorem c2_37763_p6_10590_10690 : checkR2Fast28Range 37763 37775 10590 10690 = true := by decide +kernel
private theorem c2_37763_p6_10690_10790 : checkR2Fast28Range 37763 37775 10690 10790 = true := by decide +kernel
private theorem c2_37763_p6_10790_10890 : checkR2Fast28Range 37763 37775 10790 10890 = true := by decide +kernel
private theorem c2_37763_p6_10890_10990 : checkR2Fast28Range 37763 37775 10890 10990 = true := by decide +kernel
private theorem c2_37763_p6_10990_11090 : checkR2Fast28Range 37763 37775 10990 11090 = true := by decide +kernel
private theorem c2_37763_p6_11090_11190 : checkR2Fast28Range 37763 37775 11090 11190 = true := by decide +kernel
private theorem c2_37763_p6_11190_11290 : checkR2Fast28Range 37763 37775 11190 11290 = true := by decide +kernel
private theorem c2_37763_p6_11290_11390 : checkR2Fast28Range 37763 37775 11290 11390 = true := by decide +kernel
private theorem c2_37763_p6_11390_11490 : checkR2Fast28Range 37763 37775 11390 11490 = true := by decide +kernel
private theorem c2_37763_p6_11490_11590 : checkR2Fast28Range 37763 37775 11490 11590 = true := by decide +kernel
private theorem c2_37763_p6_11590_11690 : checkR2Fast28Range 37763 37775 11590 11690 = true := by decide +kernel
private theorem c2_37763_p6_11690_11790 : checkR2Fast28Range 37763 37775 11690 11790 = true := by decide +kernel
private theorem c2_37763_p6_11790_11890 : checkR2Fast28Range 37763 37775 11790 11890 = true := by decide +kernel
private theorem c2_37763_p6_11890_11990 : checkR2Fast28Range 37763 37775 11890 11990 = true := by decide +kernel
private theorem c2_37763_p6_11990_12090 : checkR2Fast28Range 37763 37775 11990 12090 = true := by decide +kernel
private theorem c2_37763_p6_12090_12190 : checkR2Fast28Range 37763 37775 12090 12190 = true := by decide +kernel
private theorem c2_37763_p6_12190_12290 : checkR2Fast28Range 37763 37775 12190 12290 = true := by decide +kernel
private theorem c2_37763_p6_12290_12390 : checkR2Fast28Range 37763 37775 12290 12390 = true := by decide +kernel
private theorem c2_37763_p6_12390_12490 : checkR2Fast28Range 37763 37775 12390 12490 = true := by decide +kernel
private theorem c2_37763_p6_12490_12588 : checkR2Fast28Range 37763 37775 12490 12588 = true := by decide +kernel
theorem cert_r2_37763_p6 : CertRange2 37763 37775 10490 12588 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p6_10490_10590) (CertRange2.leaf c2_37763_p6_10590_10690)) (CertRange2.join (CertRange2.leaf c2_37763_p6_10690_10790) (CertRange2.join (CertRange2.leaf c2_37763_p6_10790_10890) (CertRange2.leaf c2_37763_p6_10890_10990)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p6_10990_11090) (CertRange2.leaf c2_37763_p6_11090_11190)) (CertRange2.join (CertRange2.leaf c2_37763_p6_11190_11290) (CertRange2.join (CertRange2.leaf c2_37763_p6_11290_11390) (CertRange2.leaf c2_37763_p6_11390_11490))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p6_11490_11590) (CertRange2.leaf c2_37763_p6_11590_11690)) (CertRange2.join (CertRange2.leaf c2_37763_p6_11690_11790) (CertRange2.join (CertRange2.leaf c2_37763_p6_11790_11890) (CertRange2.leaf c2_37763_p6_11890_11990)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p6_11990_12090) (CertRange2.join (CertRange2.leaf c2_37763_p6_12090_12190) (CertRange2.leaf c2_37763_p6_12190_12290))) (CertRange2.join (CertRange2.leaf c2_37763_p6_12290_12390) (CertRange2.join (CertRange2.leaf c2_37763_p6_12390_12490) (CertRange2.leaf c2_37763_p6_12490_12588))))))

end Collatz.RiseCapsShort.ChainB093
