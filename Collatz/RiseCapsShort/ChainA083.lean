import Collatz.RiseCapsShort.ChainA082

/-!
# Zero-Mathlib Kernel Certificate `ChainA083` (R2 (23446,23458) part 7/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainA083

open Collatz.RiseCapsKernel

private theorem c2_23446_p7_17584_17746 : checkR2Fast28Range 23446 23458 17584 17746 = true := by decide +kernel
private theorem c2_23446_p7_17746_17908 : checkR2Fast28Range 23446 23458 17746 17908 = true := by decide +kernel
private theorem c2_23446_p7_17908_18070 : checkR2Fast28Range 23446 23458 17908 18070 = true := by decide +kernel
private theorem c2_23446_p7_18070_18232 : checkR2Fast28Range 23446 23458 18070 18232 = true := by decide +kernel
private theorem c2_23446_p7_18232_18394 : checkR2Fast28Range 23446 23458 18232 18394 = true := by decide +kernel
private theorem c2_23446_p7_18394_18556 : checkR2Fast28Range 23446 23458 18394 18556 = true := by decide +kernel
private theorem c2_23446_p7_18556_18718 : checkR2Fast28Range 23446 23458 18556 18718 = true := by decide +kernel
private theorem c2_23446_p7_18718_18880 : checkR2Fast28Range 23446 23458 18718 18880 = true := by decide +kernel
private theorem c2_23446_p7_18880_19042 : checkR2Fast28Range 23446 23458 18880 19042 = true := by decide +kernel
private theorem c2_23446_p7_19042_19204 : checkR2Fast28Range 23446 23458 19042 19204 = true := by decide +kernel
private theorem c2_23446_p7_19204_19366 : checkR2Fast28Range 23446 23458 19204 19366 = true := by decide +kernel
private theorem c2_23446_p7_19366_19528 : checkR2Fast28Range 23446 23458 19366 19528 = true := by decide +kernel
private theorem c2_23446_p7_19528_19690 : checkR2Fast28Range 23446 23458 19528 19690 = true := by decide +kernel
private theorem c2_23446_p7_19690_19852 : checkR2Fast28Range 23446 23458 19690 19852 = true := by decide +kernel
private theorem c2_23446_p7_19852_20014 : checkR2Fast28Range 23446 23458 19852 20014 = true := by decide +kernel
private theorem c2_23446_p7_20014_20176 : checkR2Fast28Range 23446 23458 20014 20176 = true := by decide +kernel
private theorem c2_23446_p7_20176_20338 : checkR2Fast28Range 23446 23458 20176 20338 = true := by decide +kernel
private theorem c2_23446_p7_20338_20500 : checkR2Fast28Range 23446 23458 20338 20500 = true := by decide +kernel
private theorem c2_23446_p7_20500_20515 : checkR2Fast28Range 23446 23458 20500 20515 = true := by decide +kernel
theorem cert_r2_23446_p7 : CertRange2 23446 23458 17584 20515 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_17584_17746) (CertRange2.leaf c2_23446_p7_17746_17908)) (CertRange2.join (CertRange2.leaf c2_23446_p7_17908_18070) (CertRange2.leaf c2_23446_p7_18070_18232))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_18232_18394) (CertRange2.leaf c2_23446_p7_18394_18556)) (CertRange2.join (CertRange2.leaf c2_23446_p7_18556_18718) (CertRange2.join (CertRange2.leaf c2_23446_p7_18718_18880) (CertRange2.leaf c2_23446_p7_18880_19042))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_19042_19204) (CertRange2.leaf c2_23446_p7_19204_19366)) (CertRange2.join (CertRange2.leaf c2_23446_p7_19366_19528) (CertRange2.join (CertRange2.leaf c2_23446_p7_19528_19690) (CertRange2.leaf c2_23446_p7_19690_19852)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p7_19852_20014) (CertRange2.leaf c2_23446_p7_20014_20176)) (CertRange2.join (CertRange2.leaf c2_23446_p7_20176_20338) (CertRange2.join (CertRange2.leaf c2_23446_p7_20338_20500) (CertRange2.leaf c2_23446_p7_20500_20515))))))

end Collatz.RiseCapsShort.ChainA083
