import Collatz.RiseCapsShort.ChainB076

/-!
# Zero-Mathlib Kernel Certificate `ChainB077` (R2 (9040,9054) part 3/3 (3013 steps))
-/

namespace Collatz.RiseCapsShort.ChainB077

open Collatz.RiseCapsKernel

private theorem c2_9040_p3_6027_6327 : checkR2Fast28Range 9040 9054 6027 6327 = true := by decide +kernel
private theorem c2_9040_p3_6327_6627 : checkR2Fast28Range 9040 9054 6327 6627 = true := by decide +kernel
private theorem c2_9040_p3_6627_6927 : checkR2Fast28Range 9040 9054 6627 6927 = true := by decide +kernel
private theorem c2_9040_p3_6927_7227 : checkR2Fast28Range 9040 9054 6927 7227 = true := by decide +kernel
private theorem c2_9040_p3_7227_7527 : checkR2Fast28Range 9040 9054 7227 7527 = true := by decide +kernel
private theorem c2_9040_p3_7527_7827 : checkR2Fast28Range 9040 9054 7527 7827 = true := by decide +kernel
private theorem c2_9040_p3_7827_8127 : checkR2Fast28Range 9040 9054 7827 8127 = true := by decide +kernel
private theorem c2_9040_p3_8127_8427 : checkR2Fast28Range 9040 9054 8127 8427 = true := by decide +kernel
private theorem c2_9040_p3_8427_8727 : checkR2Fast28Range 9040 9054 8427 8727 = true := by decide +kernel
private theorem c2_9040_p3_8727_9027 : checkR2Fast28Range 9040 9054 8727 9027 = true := by decide +kernel
private theorem c2_9040_p3_9027_9040 : checkR2Fast28Range 9040 9054 9027 9040 = true := by decide +kernel
theorem cert_r2_9040_p3 : CertRange2 9040 9054 6027 9040 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p3_6027_6327) (CertRange2.leaf c2_9040_p3_6327_6627)) (CertRange2.join (CertRange2.leaf c2_9040_p3_6627_6927) (CertRange2.join (CertRange2.leaf c2_9040_p3_6927_7227) (CertRange2.leaf c2_9040_p3_7227_7527)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_9040_p3_7527_7827) (CertRange2.join (CertRange2.leaf c2_9040_p3_7827_8127) (CertRange2.leaf c2_9040_p3_8127_8427))) (CertRange2.join (CertRange2.leaf c2_9040_p3_8427_8727) (CertRange2.join (CertRange2.leaf c2_9040_p3_8727_9027) (CertRange2.leaf c2_9040_p3_9027_9040)))))

end Collatz.RiseCapsShort.ChainB077
