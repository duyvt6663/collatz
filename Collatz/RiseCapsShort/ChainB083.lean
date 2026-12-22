import Collatz.RiseCapsShort.ChainB082

/-!
# Zero-Mathlib Kernel Certificate `ChainB083` (R2 (23446,23458) part 8/8 (2931 steps))
-/

namespace Collatz.RiseCapsShort.ChainB083

open Collatz.RiseCapsKernel

private theorem c2_23446_p8_20515_20677 : checkR2Fast28Range 23446 23458 20515 20677 = true := by decide +kernel
private theorem c2_23446_p8_20677_20839 : checkR2Fast28Range 23446 23458 20677 20839 = true := by decide +kernel
private theorem c2_23446_p8_20839_21001 : checkR2Fast28Range 23446 23458 20839 21001 = true := by decide +kernel
private theorem c2_23446_p8_21001_21163 : checkR2Fast28Range 23446 23458 21001 21163 = true := by decide +kernel
private theorem c2_23446_p8_21163_21325 : checkR2Fast28Range 23446 23458 21163 21325 = true := by decide +kernel
private theorem c2_23446_p8_21325_21487 : checkR2Fast28Range 23446 23458 21325 21487 = true := by decide +kernel
private theorem c2_23446_p8_21487_21649 : checkR2Fast28Range 23446 23458 21487 21649 = true := by decide +kernel
private theorem c2_23446_p8_21649_21811 : checkR2Fast28Range 23446 23458 21649 21811 = true := by decide +kernel
private theorem c2_23446_p8_21811_21973 : checkR2Fast28Range 23446 23458 21811 21973 = true := by decide +kernel
private theorem c2_23446_p8_21973_22135 : checkR2Fast28Range 23446 23458 21973 22135 = true := by decide +kernel
private theorem c2_23446_p8_22135_22297 : checkR2Fast28Range 23446 23458 22135 22297 = true := by decide +kernel
private theorem c2_23446_p8_22297_22459 : checkR2Fast28Range 23446 23458 22297 22459 = true := by decide +kernel
private theorem c2_23446_p8_22459_22621 : checkR2Fast28Range 23446 23458 22459 22621 = true := by decide +kernel
private theorem c2_23446_p8_22621_22783 : checkR2Fast28Range 23446 23458 22621 22783 = true := by decide +kernel
private theorem c2_23446_p8_22783_22945 : checkR2Fast28Range 23446 23458 22783 22945 = true := by decide +kernel
private theorem c2_23446_p8_22945_23107 : checkR2Fast28Range 23446 23458 22945 23107 = true := by decide +kernel
private theorem c2_23446_p8_23107_23269 : checkR2Fast28Range 23446 23458 23107 23269 = true := by decide +kernel
private theorem c2_23446_p8_23269_23431 : checkR2Fast28Range 23446 23458 23269 23431 = true := by decide +kernel
private theorem c2_23446_p8_23431_23446 : checkR2Fast28Range 23446 23458 23431 23446 = true := by decide +kernel
theorem cert_r2_23446_p8 : CertRange2 23446 23458 20515 23446 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_20515_20677) (CertRange2.leaf c2_23446_p8_20677_20839)) (CertRange2.join (CertRange2.leaf c2_23446_p8_20839_21001) (CertRange2.leaf c2_23446_p8_21001_21163))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_21163_21325) (CertRange2.leaf c2_23446_p8_21325_21487)) (CertRange2.join (CertRange2.leaf c2_23446_p8_21487_21649) (CertRange2.join (CertRange2.leaf c2_23446_p8_21649_21811) (CertRange2.leaf c2_23446_p8_21811_21973))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_21973_22135) (CertRange2.leaf c2_23446_p8_22135_22297)) (CertRange2.join (CertRange2.leaf c2_23446_p8_22297_22459) (CertRange2.join (CertRange2.leaf c2_23446_p8_22459_22621) (CertRange2.leaf c2_23446_p8_22621_22783)))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_23446_p8_22783_22945) (CertRange2.leaf c2_23446_p8_22945_23107)) (CertRange2.join (CertRange2.leaf c2_23446_p8_23107_23269) (CertRange2.join (CertRange2.leaf c2_23446_p8_23269_23431) (CertRange2.leaf c2_23446_p8_23431_23446))))))

end Collatz.RiseCapsShort.ChainB083
