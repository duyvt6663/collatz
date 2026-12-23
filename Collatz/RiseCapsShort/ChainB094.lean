import Collatz.RiseCapsShort.ChainB093

/-!
# Zero-Mathlib Kernel Certificate `ChainB094` (R2 (37763,37775) part 9/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainB094

open Collatz.RiseCapsKernel

private theorem c2_37763_p9_16784_16884 : checkR2Fast28Range 37763 37775 16784 16884 = true := by decide +kernel
private theorem c2_37763_p9_16884_16984 : checkR2Fast28Range 37763 37775 16884 16984 = true := by decide +kernel
private theorem c2_37763_p9_16984_17084 : checkR2Fast28Range 37763 37775 16984 17084 = true := by decide +kernel
private theorem c2_37763_p9_17084_17184 : checkR2Fast28Range 37763 37775 17084 17184 = true := by decide +kernel
private theorem c2_37763_p9_17184_17284 : checkR2Fast28Range 37763 37775 17184 17284 = true := by decide +kernel
private theorem c2_37763_p9_17284_17384 : checkR2Fast28Range 37763 37775 17284 17384 = true := by decide +kernel
private theorem c2_37763_p9_17384_17484 : checkR2Fast28Range 37763 37775 17384 17484 = true := by decide +kernel
private theorem c2_37763_p9_17484_17584 : checkR2Fast28Range 37763 37775 17484 17584 = true := by decide +kernel
private theorem c2_37763_p9_17584_17684 : checkR2Fast28Range 37763 37775 17584 17684 = true := by decide +kernel
private theorem c2_37763_p9_17684_17784 : checkR2Fast28Range 37763 37775 17684 17784 = true := by decide +kernel
private theorem c2_37763_p9_17784_17884 : checkR2Fast28Range 37763 37775 17784 17884 = true := by decide +kernel
private theorem c2_37763_p9_17884_17984 : checkR2Fast28Range 37763 37775 17884 17984 = true := by decide +kernel
private theorem c2_37763_p9_17984_18084 : checkR2Fast28Range 37763 37775 17984 18084 = true := by decide +kernel
private theorem c2_37763_p9_18084_18184 : checkR2Fast28Range 37763 37775 18084 18184 = true := by decide +kernel
private theorem c2_37763_p9_18184_18284 : checkR2Fast28Range 37763 37775 18184 18284 = true := by decide +kernel
private theorem c2_37763_p9_18284_18384 : checkR2Fast28Range 37763 37775 18284 18384 = true := by decide +kernel
private theorem c2_37763_p9_18384_18484 : checkR2Fast28Range 37763 37775 18384 18484 = true := by decide +kernel
private theorem c2_37763_p9_18484_18584 : checkR2Fast28Range 37763 37775 18484 18584 = true := by decide +kernel
private theorem c2_37763_p9_18584_18684 : checkR2Fast28Range 37763 37775 18584 18684 = true := by decide +kernel
private theorem c2_37763_p9_18684_18784 : checkR2Fast28Range 37763 37775 18684 18784 = true := by decide +kernel
private theorem c2_37763_p9_18784_18882 : checkR2Fast28Range 37763 37775 18784 18882 = true := by decide +kernel
theorem cert_r2_37763_p9 : CertRange2 37763 37775 16784 18882 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_16784_16884) (CertRange2.leaf c2_37763_p9_16884_16984)) (CertRange2.join (CertRange2.leaf c2_37763_p9_16984_17084) (CertRange2.join (CertRange2.leaf c2_37763_p9_17084_17184) (CertRange2.leaf c2_37763_p9_17184_17284)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_17284_17384) (CertRange2.leaf c2_37763_p9_17384_17484)) (CertRange2.join (CertRange2.leaf c2_37763_p9_17484_17584) (CertRange2.join (CertRange2.leaf c2_37763_p9_17584_17684) (CertRange2.leaf c2_37763_p9_17684_17784))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_17784_17884) (CertRange2.leaf c2_37763_p9_17884_17984)) (CertRange2.join (CertRange2.leaf c2_37763_p9_17984_18084) (CertRange2.join (CertRange2.leaf c2_37763_p9_18084_18184) (CertRange2.leaf c2_37763_p9_18184_18284)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p9_18284_18384) (CertRange2.join (CertRange2.leaf c2_37763_p9_18384_18484) (CertRange2.leaf c2_37763_p9_18484_18584))) (CertRange2.join (CertRange2.leaf c2_37763_p9_18584_18684) (CertRange2.join (CertRange2.leaf c2_37763_p9_18684_18784) (CertRange2.leaf c2_37763_p9_18784_18882))))))

end Collatz.RiseCapsShort.ChainB094
