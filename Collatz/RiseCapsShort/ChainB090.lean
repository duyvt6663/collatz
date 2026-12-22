import Collatz.RiseCapsShort.ChainB089

/-!
# Zero-Mathlib Kernel Certificate `ChainB090` (R2 (23446,23458) part 5/11 (2131 steps))
-/

namespace Collatz.RiseCapsShort.ChainB090

open Collatz.RiseCapsKernel

private theorem c2_23446_p5_8526_8688 : checkR2Fast28Range 23446 23458 8526 8688 = true := by decide +kernel
private theorem c2_23446_p5_8688_8850 : checkR2Fast28Range 23446 23458 8688 8850 = true := by decide +kernel
private theorem c2_23446_p5_8850_9012 : checkR2Fast28Range 23446 23458 8850 9012 = true := by decide +kernel
private theorem c2_23446_p5_9012_9174 : checkR2Fast28Range 23446 23458 9012 9174 = true := by decide +kernel
private theorem c2_23446_p5_9174_9336 : checkR2Fast28Range 23446 23458 9174 9336 = true := by decide +kernel
private theorem c2_23446_p5_9336_9498 : checkR2Fast28Range 23446 23458 9336 9498 = true := by decide +kernel
private theorem c2_23446_p5_9498_9660 : checkR2Fast28Range 23446 23458 9498 9660 = true := by decide +kernel
private theorem c2_23446_p5_9660_9822 : checkR2Fast28Range 23446 23458 9660 9822 = true := by decide +kernel
private theorem c2_23446_p5_9822_9984 : checkR2Fast28Range 23446 23458 9822 9984 = true := by decide +kernel
private theorem c2_23446_p5_9984_10146 : checkR2Fast28Range 23446 23458 9984 10146 = true := by decide +kernel
private theorem c2_23446_p5_10146_10308 : checkR2Fast28Range 23446 23458 10146 10308 = true := by decide +kernel
private theorem c2_23446_p5_10308_10470 : checkR2Fast28Range 23446 23458 10308 10470 = true := by decide +kernel
private theorem c2_23446_p5_10470_10632 : checkR2Fast28Range 23446 23458 10470 10632 = true := by decide +kernel
private theorem c2_23446_p5_10632_10657 : checkR2Fast28Range 23446 23458 10632 10657 = true := by decide +kernel
theorem cert_r2_23446_p5 : CertRange2 23446 23458 8526 10657 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_8526_8688) (CertRange2.join (CertRange2.leaf c2_23446_p5_8688_8850) (CertRange2.leaf c2_23446_p5_8850_9012))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_9012_9174) (CertRange2.leaf c2_23446_p5_9174_9336)) (CertRange2.join (CertRange2.leaf c2_23446_p5_9336_9498) (CertRange2.leaf c2_23446_p5_9498_9660)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_9660_9822) (CertRange2.join (CertRange2.leaf c2_23446_p5_9822_9984) (CertRange2.leaf c2_23446_p5_9984_10146))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p5_10146_10308) (CertRange2.leaf c2_23446_p5_10308_10470)) (CertRange2.join (CertRange2.leaf c2_23446_p5_10470_10632) (CertRange2.leaf c2_23446_p5_10632_10657)))))

end Collatz.RiseCapsShort.ChainB090
