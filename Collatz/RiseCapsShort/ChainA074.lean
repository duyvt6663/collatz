import Collatz.RiseCapsShort.ChainA073

/-!
# Zero-Mathlib Kernel Certificate `ChainA074` (R2 (24305,24328) part 3/8 (3038 steps))
-/

namespace Collatz.RiseCapsShort.ChainA074

open Collatz.RiseCapsKernel

private theorem c2_24305_p3_6076_6232 : checkR2Fast28Range 24305 24328 6076 6232 = true := by decide +kernel
private theorem c2_24305_p3_6232_6388 : checkR2Fast28Range 24305 24328 6232 6388 = true := by decide +kernel
private theorem c2_24305_p3_6388_6544 : checkR2Fast28Range 24305 24328 6388 6544 = true := by decide +kernel
private theorem c2_24305_p3_6544_6700 : checkR2Fast28Range 24305 24328 6544 6700 = true := by decide +kernel
private theorem c2_24305_p3_6700_6856 : checkR2Fast28Range 24305 24328 6700 6856 = true := by decide +kernel
private theorem c2_24305_p3_6856_7012 : checkR2Fast28Range 24305 24328 6856 7012 = true := by decide +kernel
private theorem c2_24305_p3_7012_7168 : checkR2Fast28Range 24305 24328 7012 7168 = true := by decide +kernel
private theorem c2_24305_p3_7168_7324 : checkR2Fast28Range 24305 24328 7168 7324 = true := by decide +kernel
private theorem c2_24305_p3_7324_7480 : checkR2Fast28Range 24305 24328 7324 7480 = true := by decide +kernel
private theorem c2_24305_p3_7480_7636 : checkR2Fast28Range 24305 24328 7480 7636 = true := by decide +kernel
private theorem c2_24305_p3_7636_7792 : checkR2Fast28Range 24305 24328 7636 7792 = true := by decide +kernel
private theorem c2_24305_p3_7792_7948 : checkR2Fast28Range 24305 24328 7792 7948 = true := by decide +kernel
private theorem c2_24305_p3_7948_8104 : checkR2Fast28Range 24305 24328 7948 8104 = true := by decide +kernel
private theorem c2_24305_p3_8104_8260 : checkR2Fast28Range 24305 24328 8104 8260 = true := by decide +kernel
private theorem c2_24305_p3_8260_8416 : checkR2Fast28Range 24305 24328 8260 8416 = true := by decide +kernel
private theorem c2_24305_p3_8416_8572 : checkR2Fast28Range 24305 24328 8416 8572 = true := by decide +kernel
private theorem c2_24305_p3_8572_8728 : checkR2Fast28Range 24305 24328 8572 8728 = true := by decide +kernel
private theorem c2_24305_p3_8728_8884 : checkR2Fast28Range 24305 24328 8728 8884 = true := by decide +kernel
private theorem c2_24305_p3_8884_9040 : checkR2Fast28Range 24305 24328 8884 9040 = true := by decide +kernel
private theorem c2_24305_p3_9040_9114 : checkR2Fast28Range 24305 24328 9040 9114 = true := by decide +kernel
theorem cert_r2_24305_p3 : CertRange2 24305 24328 6076 9114 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_6076_6232) (CertRange2.leaf c2_24305_p3_6232_6388)) (CertRange2.join (CertRange2.leaf c2_24305_p3_6388_6544) (CertRange2.join (CertRange2.leaf c2_24305_p3_6544_6700) (CertRange2.leaf c2_24305_p3_6700_6856)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_6856_7012) (CertRange2.leaf c2_24305_p3_7012_7168)) (CertRange2.join (CertRange2.leaf c2_24305_p3_7168_7324) (CertRange2.join (CertRange2.leaf c2_24305_p3_7324_7480) (CertRange2.leaf c2_24305_p3_7480_7636))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_7636_7792) (CertRange2.leaf c2_24305_p3_7792_7948)) (CertRange2.join (CertRange2.leaf c2_24305_p3_7948_8104) (CertRange2.join (CertRange2.leaf c2_24305_p3_8104_8260) (CertRange2.leaf c2_24305_p3_8260_8416)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_24305_p3_8416_8572) (CertRange2.leaf c2_24305_p3_8572_8728)) (CertRange2.join (CertRange2.leaf c2_24305_p3_8728_8884) (CertRange2.join (CertRange2.leaf c2_24305_p3_8884_9040) (CertRange2.leaf c2_24305_p3_9040_9114))))))

end Collatz.RiseCapsShort.ChainA074
