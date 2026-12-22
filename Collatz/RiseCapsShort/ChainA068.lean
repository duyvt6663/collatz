import Collatz.RiseCapsShort.ChainA067

/-!
# Zero-Mathlib Kernel Certificate `ChainA068` (R2 (37763,37775) part 4/12 (3147 steps))
-/

namespace Collatz.RiseCapsShort.ChainA068

open Collatz.RiseCapsKernel

private theorem c2_37763_p4_9441_9541 : checkR2Fast28Range 37763 37775 9441 9541 = true := by decide +kernel
private theorem c2_37763_p4_9541_9641 : checkR2Fast28Range 37763 37775 9541 9641 = true := by decide +kernel
private theorem c2_37763_p4_9641_9741 : checkR2Fast28Range 37763 37775 9641 9741 = true := by decide +kernel
private theorem c2_37763_p4_9741_9841 : checkR2Fast28Range 37763 37775 9741 9841 = true := by decide +kernel
private theorem c2_37763_p4_9841_9941 : checkR2Fast28Range 37763 37775 9841 9941 = true := by decide +kernel
private theorem c2_37763_p4_9941_10041 : checkR2Fast28Range 37763 37775 9941 10041 = true := by decide +kernel
private theorem c2_37763_p4_10041_10141 : checkR2Fast28Range 37763 37775 10041 10141 = true := by decide +kernel
private theorem c2_37763_p4_10141_10241 : checkR2Fast28Range 37763 37775 10141 10241 = true := by decide +kernel
private theorem c2_37763_p4_10241_10341 : checkR2Fast28Range 37763 37775 10241 10341 = true := by decide +kernel
private theorem c2_37763_p4_10341_10441 : checkR2Fast28Range 37763 37775 10341 10441 = true := by decide +kernel
private theorem c2_37763_p4_10441_10541 : checkR2Fast28Range 37763 37775 10441 10541 = true := by decide +kernel
private theorem c2_37763_p4_10541_10641 : checkR2Fast28Range 37763 37775 10541 10641 = true := by decide +kernel
private theorem c2_37763_p4_10641_10741 : checkR2Fast28Range 37763 37775 10641 10741 = true := by decide +kernel
private theorem c2_37763_p4_10741_10841 : checkR2Fast28Range 37763 37775 10741 10841 = true := by decide +kernel
private theorem c2_37763_p4_10841_10941 : checkR2Fast28Range 37763 37775 10841 10941 = true := by decide +kernel
private theorem c2_37763_p4_10941_11041 : checkR2Fast28Range 37763 37775 10941 11041 = true := by decide +kernel
private theorem c2_37763_p4_11041_11141 : checkR2Fast28Range 37763 37775 11041 11141 = true := by decide +kernel
private theorem c2_37763_p4_11141_11241 : checkR2Fast28Range 37763 37775 11141 11241 = true := by decide +kernel
private theorem c2_37763_p4_11241_11341 : checkR2Fast28Range 37763 37775 11241 11341 = true := by decide +kernel
private theorem c2_37763_p4_11341_11441 : checkR2Fast28Range 37763 37775 11341 11441 = true := by decide +kernel
private theorem c2_37763_p4_11441_11541 : checkR2Fast28Range 37763 37775 11441 11541 = true := by decide +kernel
private theorem c2_37763_p4_11541_11641 : checkR2Fast28Range 37763 37775 11541 11641 = true := by decide +kernel
private theorem c2_37763_p4_11641_11741 : checkR2Fast28Range 37763 37775 11641 11741 = true := by decide +kernel
private theorem c2_37763_p4_11741_11841 : checkR2Fast28Range 37763 37775 11741 11841 = true := by decide +kernel
private theorem c2_37763_p4_11841_11941 : checkR2Fast28Range 37763 37775 11841 11941 = true := by decide +kernel
private theorem c2_37763_p4_11941_12041 : checkR2Fast28Range 37763 37775 11941 12041 = true := by decide +kernel
private theorem c2_37763_p4_12041_12141 : checkR2Fast28Range 37763 37775 12041 12141 = true := by decide +kernel
private theorem c2_37763_p4_12141_12241 : checkR2Fast28Range 37763 37775 12141 12241 = true := by decide +kernel
private theorem c2_37763_p4_12241_12341 : checkR2Fast28Range 37763 37775 12241 12341 = true := by decide +kernel
private theorem c2_37763_p4_12341_12441 : checkR2Fast28Range 37763 37775 12341 12441 = true := by decide +kernel
private theorem c2_37763_p4_12441_12541 : checkR2Fast28Range 37763 37775 12441 12541 = true := by decide +kernel
private theorem c2_37763_p4_12541_12588 : checkR2Fast28Range 37763 37775 12541 12588 = true := by decide +kernel
theorem cert_r2_37763_p4 : CertRange2 37763 37775 9441 12588 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_9441_9541) (CertRange2.leaf c2_37763_p4_9541_9641)) (CertRange2.join (CertRange2.leaf c2_37763_p4_9641_9741) (CertRange2.leaf c2_37763_p4_9741_9841))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_9841_9941) (CertRange2.leaf c2_37763_p4_9941_10041)) (CertRange2.join (CertRange2.leaf c2_37763_p4_10041_10141) (CertRange2.leaf c2_37763_p4_10141_10241)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_10241_10341) (CertRange2.leaf c2_37763_p4_10341_10441)) (CertRange2.join (CertRange2.leaf c2_37763_p4_10441_10541) (CertRange2.leaf c2_37763_p4_10541_10641))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_10641_10741) (CertRange2.leaf c2_37763_p4_10741_10841)) (CertRange2.join (CertRange2.leaf c2_37763_p4_10841_10941) (CertRange2.leaf c2_37763_p4_10941_11041))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_11041_11141) (CertRange2.leaf c2_37763_p4_11141_11241)) (CertRange2.join (CertRange2.leaf c2_37763_p4_11241_11341) (CertRange2.leaf c2_37763_p4_11341_11441))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_11441_11541) (CertRange2.leaf c2_37763_p4_11541_11641)) (CertRange2.join (CertRange2.leaf c2_37763_p4_11641_11741) (CertRange2.leaf c2_37763_p4_11741_11841)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_11841_11941) (CertRange2.leaf c2_37763_p4_11941_12041)) (CertRange2.join (CertRange2.leaf c2_37763_p4_12041_12141) (CertRange2.leaf c2_37763_p4_12141_12241))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_12241_12341) (CertRange2.leaf c2_37763_p4_12341_12441)) (CertRange2.join (CertRange2.leaf c2_37763_p4_12441_12541) (CertRange2.leaf c2_37763_p4_12541_12588))))))

end Collatz.RiseCapsShort.ChainA068
