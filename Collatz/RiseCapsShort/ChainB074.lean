import Collatz.RiseCapsShort.ChainB073

/-!
# Zero-Mathlib Kernel Certificate `ChainB074` (R2 (24305,24328) part 4/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainB074

open Collatz.RiseCapsKernel

private theorem c2_24305_p4_9114_9270 : checkR2Fast28Range 24305 24328 9114 9270 = true := by decide +kernel
private theorem c2_24305_p4_9270_9426 : checkR2Fast28Range 24305 24328 9270 9426 = true := by decide +kernel
private theorem c2_24305_p4_9426_9582 : checkR2Fast28Range 24305 24328 9426 9582 = true := by decide +kernel
private theorem c2_24305_p4_9582_9738 : checkR2Fast28Range 24305 24328 9582 9738 = true := by decide +kernel
private theorem c2_24305_p4_9738_9894 : checkR2Fast28Range 24305 24328 9738 9894 = true := by decide +kernel
private theorem c2_24305_p4_9894_10050 : checkR2Fast28Range 24305 24328 9894 10050 = true := by decide +kernel
private theorem c2_24305_p4_10050_10206 : checkR2Fast28Range 24305 24328 10050 10206 = true := by decide +kernel
private theorem c2_24305_p4_10206_10362 : checkR2Fast28Range 24305 24328 10206 10362 = true := by decide +kernel
private theorem c2_24305_p4_10362_10518 : checkR2Fast28Range 24305 24328 10362 10518 = true := by decide +kernel
private theorem c2_24305_p4_10518_10674 : checkR2Fast28Range 24305 24328 10518 10674 = true := by decide +kernel
private theorem c2_24305_p4_10674_10830 : checkR2Fast28Range 24305 24328 10674 10830 = true := by decide +kernel
private theorem c2_24305_p4_10830_10986 : checkR2Fast28Range 24305 24328 10830 10986 = true := by decide +kernel
private theorem c2_24305_p4_10986_11142 : checkR2Fast28Range 24305 24328 10986 11142 = true := by decide +kernel
private theorem c2_24305_p4_11142_11298 : checkR2Fast28Range 24305 24328 11142 11298 = true := by decide +kernel
private theorem c2_24305_p4_11298_11454 : checkR2Fast28Range 24305 24328 11298 11454 = true := by decide +kernel
private theorem c2_24305_p4_11454_11610 : checkR2Fast28Range 24305 24328 11454 11610 = true := by decide +kernel
private theorem c2_24305_p4_11610_11766 : checkR2Fast28Range 24305 24328 11610 11766 = true := by decide +kernel
private theorem c2_24305_p4_11766_11922 : checkR2Fast28Range 24305 24328 11766 11922 = true := by decide +kernel
private theorem c2_24305_p4_11922_12078 : checkR2Fast28Range 24305 24328 11922 12078 = true := by decide +kernel
private theorem c2_24305_p4_12078_12152 : checkR2Fast28Range 24305 24328 12078 12152 = true := by decide +kernel
theorem cert_r2_24305_p4 : CertRange2 24305 24328 9114 12152 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_9114_9270) (CertRange2.leaf c2_24305_p4_9270_9426)) (CertRange2.join (CertRange2.leaf c2_24305_p4_9426_9582) (CertRange2.join (CertRange2.leaf c2_24305_p4_9582_9738) (CertRange2.leaf c2_24305_p4_9738_9894)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_9894_10050) (CertRange2.leaf c2_24305_p4_10050_10206)) (CertRange2.join (CertRange2.leaf c2_24305_p4_10206_10362) (CertRange2.join (CertRange2.leaf c2_24305_p4_10362_10518) (CertRange2.leaf c2_24305_p4_10518_10674))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_10674_10830) (CertRange2.leaf c2_24305_p4_10830_10986)) (CertRange2.join (CertRange2.leaf c2_24305_p4_10986_11142) (CertRange2.join (CertRange2.leaf c2_24305_p4_11142_11298) (CertRange2.leaf c2_24305_p4_11298_11454)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p4_11454_11610) (CertRange2.leaf c2_24305_p4_11610_11766)) (CertRange2.join (CertRange2.leaf c2_24305_p4_11766_11922) (CertRange2.join (CertRange2.leaf c2_24305_p4_11922_12078) (CertRange2.leaf c2_24305_p4_12078_12152))))))

end Collatz.RiseCapsShort.ChainB074
