import Collatz.RiseCapsShort.ChainB072

/-!
# Zero-Mathlib Kernel Certificate `ChainB073` (R2 (24305,24328) part 2/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainB073

open Collatz.RiseCapsKernel

private theorem c2_24305_p2_3038_3194 : checkR2Fast28Range 24305 24328 3038 3194 = true := by decide +kernel
private theorem c2_24305_p2_3194_3350 : checkR2Fast28Range 24305 24328 3194 3350 = true := by decide +kernel
private theorem c2_24305_p2_3350_3506 : checkR2Fast28Range 24305 24328 3350 3506 = true := by decide +kernel
private theorem c2_24305_p2_3506_3662 : checkR2Fast28Range 24305 24328 3506 3662 = true := by decide +kernel
private theorem c2_24305_p2_3662_3818 : checkR2Fast28Range 24305 24328 3662 3818 = true := by decide +kernel
private theorem c2_24305_p2_3818_3974 : checkR2Fast28Range 24305 24328 3818 3974 = true := by decide +kernel
private theorem c2_24305_p2_3974_4130 : checkR2Fast28Range 24305 24328 3974 4130 = true := by decide +kernel
private theorem c2_24305_p2_4130_4286 : checkR2Fast28Range 24305 24328 4130 4286 = true := by decide +kernel
private theorem c2_24305_p2_4286_4442 : checkR2Fast28Range 24305 24328 4286 4442 = true := by decide +kernel
private theorem c2_24305_p2_4442_4598 : checkR2Fast28Range 24305 24328 4442 4598 = true := by decide +kernel
private theorem c2_24305_p2_4598_4754 : checkR2Fast28Range 24305 24328 4598 4754 = true := by decide +kernel
private theorem c2_24305_p2_4754_4910 : checkR2Fast28Range 24305 24328 4754 4910 = true := by decide +kernel
private theorem c2_24305_p2_4910_5066 : checkR2Fast28Range 24305 24328 4910 5066 = true := by decide +kernel
private theorem c2_24305_p2_5066_5222 : checkR2Fast28Range 24305 24328 5066 5222 = true := by decide +kernel
private theorem c2_24305_p2_5222_5378 : checkR2Fast28Range 24305 24328 5222 5378 = true := by decide +kernel
private theorem c2_24305_p2_5378_5534 : checkR2Fast28Range 24305 24328 5378 5534 = true := by decide +kernel
private theorem c2_24305_p2_5534_5690 : checkR2Fast28Range 24305 24328 5534 5690 = true := by decide +kernel
private theorem c2_24305_p2_5690_5846 : checkR2Fast28Range 24305 24328 5690 5846 = true := by decide +kernel
private theorem c2_24305_p2_5846_6002 : checkR2Fast28Range 24305 24328 5846 6002 = true := by decide +kernel
private theorem c2_24305_p2_6002_6076 : checkR2Fast28Range 24305 24328 6002 6076 = true := by decide +kernel
theorem cert_r2_24305_p2 : CertRange2 24305 24328 3038 6076 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_3038_3194) (CertRange2.leaf c2_24305_p2_3194_3350)) (CertRange2.join (CertRange2.leaf c2_24305_p2_3350_3506) (CertRange2.join (CertRange2.leaf c2_24305_p2_3506_3662) (CertRange2.leaf c2_24305_p2_3662_3818)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_3818_3974) (CertRange2.leaf c2_24305_p2_3974_4130)) (CertRange2.join (CertRange2.leaf c2_24305_p2_4130_4286) (CertRange2.join (CertRange2.leaf c2_24305_p2_4286_4442) (CertRange2.leaf c2_24305_p2_4442_4598))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_4598_4754) (CertRange2.leaf c2_24305_p2_4754_4910)) (CertRange2.join (CertRange2.leaf c2_24305_p2_4910_5066) (CertRange2.join (CertRange2.leaf c2_24305_p2_5066_5222) (CertRange2.leaf c2_24305_p2_5222_5378)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p2_5378_5534) (CertRange2.leaf c2_24305_p2_5534_5690)) (CertRange2.join (CertRange2.leaf c2_24305_p2_5690_5846) (CertRange2.join (CertRange2.leaf c2_24305_p2_5846_6002) (CertRange2.leaf c2_24305_p2_6002_6076))))))

end Collatz.RiseCapsShort.ChainB073
