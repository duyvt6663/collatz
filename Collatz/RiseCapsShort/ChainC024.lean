import Collatz.RiseCapsShort.ChainC023

/-!
# Zero-Mathlib Kernel Certificate `ChainC024` (Legacy tiny R2 batch A (54..835))
-/

namespace Collatz.RiseCapsShort.ChainC024

open Collatz.RiseCapsKernel

private theorem c2_leg_54_58_0_54 : checkR2Range 54 58 0 54 = true := by decide +kernel
theorem cert_r2_leg_54_58 : CertLegacyR2 54 58 0 54 :=
  (CertLegacyR2.leaf c2_leg_54_58_0_54)

private theorem c2_leg_123_128_0_123 : checkR2Range 123 128 0 123 = true := by decide +kernel
theorem cert_r2_leg_123_128 : CertLegacyR2 123 128 0 123 :=
  (CertLegacyR2.leaf c2_leg_123_128_0_123)

private theorem c2_leg_315_322_0_160 : checkR2Range 315 322 0 160 = true := by decide +kernel
private theorem c2_leg_315_322_160_315 : checkR2Range 315 322 160 315 = true := by decide +kernel
theorem cert_r2_leg_315_322 : CertLegacyR2 315 322 0 315 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_315_322_0_160) (CertLegacyR2.leaf c2_leg_315_322_160_315))

private theorem c2_leg_504_514_0_170 : checkR2Range 504 514 0 170 = true := by decide +kernel
private theorem c2_leg_504_514_170_340 : checkR2Range 504 514 170 340 = true := by decide +kernel
private theorem c2_leg_504_514_340_504 : checkR2Range 504 514 340 504 = true := by decide +kernel
theorem cert_r2_leg_504_514 : CertLegacyR2 504 514 0 504 :=
  (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_504_514_0_170) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_504_514_170_340) (CertLegacyR2.leaf c2_leg_504_514_340_504)))

private theorem c2_leg_807_819_0_210 : checkR2Range 807 819 0 210 = true := by decide +kernel
private theorem c2_leg_807_819_210_420 : checkR2Range 807 819 210 420 = true := by decide +kernel
private theorem c2_leg_807_819_420_630 : checkR2Range 807 819 420 630 = true := by decide +kernel
private theorem c2_leg_807_819_630_807 : checkR2Range 807 819 630 807 = true := by decide +kernel
theorem cert_r2_leg_807_819 : CertLegacyR2 807 819 0 807 :=
  (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_807_819_0_210) (CertLegacyR2.leaf c2_leg_807_819_210_420)) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_807_819_420_630) (CertLegacyR2.leaf c2_leg_807_819_630_807)))

private theorem c2_leg_835_842_0_210 : checkR2Range 835 842 0 210 = true := by decide +kernel
private theorem c2_leg_835_842_210_420 : checkR2Range 835 842 210 420 = true := by decide +kernel
private theorem c2_leg_835_842_420_630 : checkR2Range 835 842 420 630 = true := by decide +kernel
private theorem c2_leg_835_842_630_835 : checkR2Range 835 842 630 835 = true := by decide +kernel
theorem cert_r2_leg_835_842 : CertLegacyR2 835 842 0 835 :=
  (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_835_842_0_210) (CertLegacyR2.leaf c2_leg_835_842_210_420)) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_835_842_420_630) (CertLegacyR2.leaf c2_leg_835_842_630_835)))

end Collatz.RiseCapsShort.ChainC024
