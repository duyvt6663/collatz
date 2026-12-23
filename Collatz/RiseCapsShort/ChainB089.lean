import Collatz.RiseCapsShort.ChainB088

/-!
# Zero-Mathlib Kernel Certificate `ChainB089` (R2 (23446,23458) part 10/11 (2132 steps))
-/

namespace Collatz.RiseCapsShort.ChainB089

open Collatz.RiseCapsKernel

private theorem c2_23446_p10_19183_19345 : checkR2Fast28Range 23446 23458 19183 19345 = true := by decide +kernel
private theorem c2_23446_p10_19345_19507 : checkR2Fast28Range 23446 23458 19345 19507 = true := by decide +kernel
private theorem c2_23446_p10_19507_19669 : checkR2Fast28Range 23446 23458 19507 19669 = true := by decide +kernel
private theorem c2_23446_p10_19669_19831 : checkR2Fast28Range 23446 23458 19669 19831 = true := by decide +kernel
private theorem c2_23446_p10_19831_19993 : checkR2Fast28Range 23446 23458 19831 19993 = true := by decide +kernel
private theorem c2_23446_p10_19993_20155 : checkR2Fast28Range 23446 23458 19993 20155 = true := by decide +kernel
private theorem c2_23446_p10_20155_20317 : checkR2Fast28Range 23446 23458 20155 20317 = true := by decide +kernel
private theorem c2_23446_p10_20317_20479 : checkR2Fast28Range 23446 23458 20317 20479 = true := by decide +kernel
private theorem c2_23446_p10_20479_20641 : checkR2Fast28Range 23446 23458 20479 20641 = true := by decide +kernel
private theorem c2_23446_p10_20641_20803 : checkR2Fast28Range 23446 23458 20641 20803 = true := by decide +kernel
private theorem c2_23446_p10_20803_20965 : checkR2Fast28Range 23446 23458 20803 20965 = true := by decide +kernel
private theorem c2_23446_p10_20965_21127 : checkR2Fast28Range 23446 23458 20965 21127 = true := by decide +kernel
private theorem c2_23446_p10_21127_21289 : checkR2Fast28Range 23446 23458 21127 21289 = true := by decide +kernel
private theorem c2_23446_p10_21289_21315 : checkR2Fast28Range 23446 23458 21289 21315 = true := by decide +kernel
theorem cert_r2_23446_p10 : CertRange2 23446 23458 19183 21315 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p10_19183_19345) (CertRange2.join (CertRange2.leaf c2_23446_p10_19345_19507) (CertRange2.leaf c2_23446_p10_19507_19669))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p10_19669_19831) (CertRange2.leaf c2_23446_p10_19831_19993)) (CertRange2.join (CertRange2.leaf c2_23446_p10_19993_20155) (CertRange2.leaf c2_23446_p10_20155_20317)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p10_20317_20479) (CertRange2.join (CertRange2.leaf c2_23446_p10_20479_20641) (CertRange2.leaf c2_23446_p10_20641_20803))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p10_20803_20965) (CertRange2.leaf c2_23446_p10_20965_21127)) (CertRange2.join (CertRange2.leaf c2_23446_p10_21127_21289) (CertRange2.leaf c2_23446_p10_21289_21315)))))

end Collatz.RiseCapsShort.ChainB089
