import Collatz.RiseCapsShort.ChainB083

/-!
# Zero-Mathlib Kernel Certificate `ChainB084` (R2 (23446,23458) part 6/8 (2930 steps))
-/

namespace Collatz.RiseCapsShort.ChainB084

open Collatz.RiseCapsKernel

private theorem c2_23446_p6_14654_14816 : checkR2Fast28Range 23446 23458 14654 14816 = true := by decide +kernel
private theorem c2_23446_p6_14816_14978 : checkR2Fast28Range 23446 23458 14816 14978 = true := by decide +kernel
private theorem c2_23446_p6_14978_15140 : checkR2Fast28Range 23446 23458 14978 15140 = true := by decide +kernel
private theorem c2_23446_p6_15140_15302 : checkR2Fast28Range 23446 23458 15140 15302 = true := by decide +kernel
private theorem c2_23446_p6_15302_15464 : checkR2Fast28Range 23446 23458 15302 15464 = true := by decide +kernel
private theorem c2_23446_p6_15464_15626 : checkR2Fast28Range 23446 23458 15464 15626 = true := by decide +kernel
private theorem c2_23446_p6_15626_15788 : checkR2Fast28Range 23446 23458 15626 15788 = true := by decide +kernel
private theorem c2_23446_p6_15788_15950 : checkR2Fast28Range 23446 23458 15788 15950 = true := by decide +kernel
private theorem c2_23446_p6_15950_16112 : checkR2Fast28Range 23446 23458 15950 16112 = true := by decide +kernel
private theorem c2_23446_p6_16112_16274 : checkR2Fast28Range 23446 23458 16112 16274 = true := by decide +kernel
private theorem c2_23446_p6_16274_16436 : checkR2Fast28Range 23446 23458 16274 16436 = true := by decide +kernel
private theorem c2_23446_p6_16436_16598 : checkR2Fast28Range 23446 23458 16436 16598 = true := by decide +kernel
private theorem c2_23446_p6_16598_16760 : checkR2Fast28Range 23446 23458 16598 16760 = true := by decide +kernel
private theorem c2_23446_p6_16760_16922 : checkR2Fast28Range 23446 23458 16760 16922 = true := by decide +kernel
private theorem c2_23446_p6_16922_17084 : checkR2Fast28Range 23446 23458 16922 17084 = true := by decide +kernel
private theorem c2_23446_p6_17084_17246 : checkR2Fast28Range 23446 23458 17084 17246 = true := by decide +kernel
private theorem c2_23446_p6_17246_17408 : checkR2Fast28Range 23446 23458 17246 17408 = true := by decide +kernel
private theorem c2_23446_p6_17408_17570 : checkR2Fast28Range 23446 23458 17408 17570 = true := by decide +kernel
private theorem c2_23446_p6_17570_17584 : checkR2Fast28Range 23446 23458 17570 17584 = true := by decide +kernel
theorem cert_r2_23446_p6 : CertRange2 23446 23458 14654 17584 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_14654_14816) (CertRange2.leaf c2_23446_p6_14816_14978)) (CertRange2.join (CertRange2.leaf c2_23446_p6_14978_15140) (CertRange2.leaf c2_23446_p6_15140_15302))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_15302_15464) (CertRange2.leaf c2_23446_p6_15464_15626)) (CertRange2.join (CertRange2.leaf c2_23446_p6_15626_15788) (CertRange2.join (CertRange2.leaf c2_23446_p6_15788_15950) (CertRange2.leaf c2_23446_p6_15950_16112))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_16112_16274) (CertRange2.leaf c2_23446_p6_16274_16436)) (CertRange2.join (CertRange2.leaf c2_23446_p6_16436_16598) (CertRange2.join (CertRange2.leaf c2_23446_p6_16598_16760) (CertRange2.leaf c2_23446_p6_16760_16922)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p6_16922_17084) (CertRange2.leaf c2_23446_p6_17084_17246)) (CertRange2.join (CertRange2.leaf c2_23446_p6_17246_17408) (CertRange2.join (CertRange2.leaf c2_23446_p6_17408_17570) (CertRange2.leaf c2_23446_p6_17570_17584))))))

end Collatz.RiseCapsShort.ChainB084
