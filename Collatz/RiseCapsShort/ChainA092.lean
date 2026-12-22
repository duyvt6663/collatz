import Collatz.RiseCapsShort.ChainA091

/-!
# Zero-Mathlib Kernel Certificate `ChainA092` (R2 (37763,37775) part 4/18 (2098 steps))
-/

namespace Collatz.RiseCapsShort.ChainA092

open Collatz.RiseCapsKernel

private theorem c2_37763_p4_6294_6394 : checkR2Fast28Range 37763 37775 6294 6394 = true := by decide +kernel
private theorem c2_37763_p4_6394_6494 : checkR2Fast28Range 37763 37775 6394 6494 = true := by decide +kernel
private theorem c2_37763_p4_6494_6594 : checkR2Fast28Range 37763 37775 6494 6594 = true := by decide +kernel
private theorem c2_37763_p4_6594_6694 : checkR2Fast28Range 37763 37775 6594 6694 = true := by decide +kernel
private theorem c2_37763_p4_6694_6794 : checkR2Fast28Range 37763 37775 6694 6794 = true := by decide +kernel
private theorem c2_37763_p4_6794_6894 : checkR2Fast28Range 37763 37775 6794 6894 = true := by decide +kernel
private theorem c2_37763_p4_6894_6994 : checkR2Fast28Range 37763 37775 6894 6994 = true := by decide +kernel
private theorem c2_37763_p4_6994_7094 : checkR2Fast28Range 37763 37775 6994 7094 = true := by decide +kernel
private theorem c2_37763_p4_7094_7194 : checkR2Fast28Range 37763 37775 7094 7194 = true := by decide +kernel
private theorem c2_37763_p4_7194_7294 : checkR2Fast28Range 37763 37775 7194 7294 = true := by decide +kernel
private theorem c2_37763_p4_7294_7394 : checkR2Fast28Range 37763 37775 7294 7394 = true := by decide +kernel
private theorem c2_37763_p4_7394_7494 : checkR2Fast28Range 37763 37775 7394 7494 = true := by decide +kernel
private theorem c2_37763_p4_7494_7594 : checkR2Fast28Range 37763 37775 7494 7594 = true := by decide +kernel
private theorem c2_37763_p4_7594_7694 : checkR2Fast28Range 37763 37775 7594 7694 = true := by decide +kernel
private theorem c2_37763_p4_7694_7794 : checkR2Fast28Range 37763 37775 7694 7794 = true := by decide +kernel
private theorem c2_37763_p4_7794_7894 : checkR2Fast28Range 37763 37775 7794 7894 = true := by decide +kernel
private theorem c2_37763_p4_7894_7994 : checkR2Fast28Range 37763 37775 7894 7994 = true := by decide +kernel
private theorem c2_37763_p4_7994_8094 : checkR2Fast28Range 37763 37775 7994 8094 = true := by decide +kernel
private theorem c2_37763_p4_8094_8194 : checkR2Fast28Range 37763 37775 8094 8194 = true := by decide +kernel
private theorem c2_37763_p4_8194_8294 : checkR2Fast28Range 37763 37775 8194 8294 = true := by decide +kernel
private theorem c2_37763_p4_8294_8392 : checkR2Fast28Range 37763 37775 8294 8392 = true := by decide +kernel
theorem cert_r2_37763_p4 : CertRange2 37763 37775 6294 8392 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_6294_6394) (CertRange2.leaf c2_37763_p4_6394_6494)) (CertRange2.join (CertRange2.leaf c2_37763_p4_6494_6594) (CertRange2.join (CertRange2.leaf c2_37763_p4_6594_6694) (CertRange2.leaf c2_37763_p4_6694_6794)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_6794_6894) (CertRange2.leaf c2_37763_p4_6894_6994)) (CertRange2.join (CertRange2.leaf c2_37763_p4_6994_7094) (CertRange2.join (CertRange2.leaf c2_37763_p4_7094_7194) (CertRange2.leaf c2_37763_p4_7194_7294))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_7294_7394) (CertRange2.leaf c2_37763_p4_7394_7494)) (CertRange2.join (CertRange2.leaf c2_37763_p4_7494_7594) (CertRange2.join (CertRange2.leaf c2_37763_p4_7594_7694) (CertRange2.leaf c2_37763_p4_7694_7794)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p4_7794_7894) (CertRange2.join (CertRange2.leaf c2_37763_p4_7894_7994) (CertRange2.leaf c2_37763_p4_7994_8094))) (CertRange2.join (CertRange2.leaf c2_37763_p4_8094_8194) (CertRange2.join (CertRange2.leaf c2_37763_p4_8194_8294) (CertRange2.leaf c2_37763_p4_8294_8392))))))

end Collatz.RiseCapsShort.ChainA092
