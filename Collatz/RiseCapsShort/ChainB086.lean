import Collatz.RiseCapsShort.ChainB085

/-!
# Zero-Mathlib Kernel Certificate `ChainB086` (R2 (11665,11686) part 4/4 (2916 steps))
-/

namespace Collatz.RiseCapsShort.ChainB086

open Collatz.RiseCapsKernel

private theorem c2_11665_p4_8749_9049 : checkR2Fast28Range 11665 11686 8749 9049 = true := by decide +kernel
private theorem c2_11665_p4_9049_9349 : checkR2Fast28Range 11665 11686 9049 9349 = true := by decide +kernel
private theorem c2_11665_p4_9349_9649 : checkR2Fast28Range 11665 11686 9349 9649 = true := by decide +kernel
private theorem c2_11665_p4_9649_9949 : checkR2Fast28Range 11665 11686 9649 9949 = true := by decide +kernel
private theorem c2_11665_p4_9949_10249 : checkR2Fast28Range 11665 11686 9949 10249 = true := by decide +kernel
private theorem c2_11665_p4_10249_10549 : checkR2Fast28Range 11665 11686 10249 10549 = true := by decide +kernel
private theorem c2_11665_p4_10549_10849 : checkR2Fast28Range 11665 11686 10549 10849 = true := by decide +kernel
private theorem c2_11665_p4_10849_11149 : checkR2Fast28Range 11665 11686 10849 11149 = true := by decide +kernel
private theorem c2_11665_p4_11149_11449 : checkR2Fast28Range 11665 11686 11149 11449 = true := by decide +kernel
private theorem c2_11665_p4_11449_11665 : checkR2Fast28Range 11665 11686 11449 11665 = true := by decide +kernel
theorem cert_r2_11665_p4 : CertRange2 11665 11686 8749 11665 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p4_8749_9049) (CertRange2.leaf c2_11665_p4_9049_9349)) (CertRange2.join (CertRange2.leaf c2_11665_p4_9349_9649) (CertRange2.join (CertRange2.leaf c2_11665_p4_9649_9949) (CertRange2.leaf c2_11665_p4_9949_10249)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_11665_p4_10249_10549) (CertRange2.leaf c2_11665_p4_10549_10849)) (CertRange2.join (CertRange2.leaf c2_11665_p4_10849_11149) (CertRange2.join (CertRange2.leaf c2_11665_p4_11149_11449) (CertRange2.leaf c2_11665_p4_11449_11665)))))

end Collatz.RiseCapsShort.ChainB086
