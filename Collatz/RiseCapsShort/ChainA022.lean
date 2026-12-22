import Collatz.RiseCapsShort.ChainA021

/-!
# Zero-Mathlib Kernel Certificate `ChainA022` (Legacy tiny R2 batch B (1111, 1344))
-/

namespace Collatz.RiseCapsShort.ChainA022

open Collatz.RiseCapsKernel

private theorem c2_leg_1111_1120_0_200 : checkR2Range 1111 1120 0 200 = true := by decide +kernel
private theorem c2_leg_1111_1120_200_400 : checkR2Range 1111 1120 200 400 = true := by decide +kernel
private theorem c2_leg_1111_1120_400_600 : checkR2Range 1111 1120 400 600 = true := by decide +kernel
private theorem c2_leg_1111_1120_600_800 : checkR2Range 1111 1120 600 800 = true := by decide +kernel
private theorem c2_leg_1111_1120_800_1000 : checkR2Range 1111 1120 800 1000 = true := by decide +kernel
private theorem c2_leg_1111_1120_1000_1111 : checkR2Range 1111 1120 1000 1111 = true := by decide +kernel
theorem cert_r2_leg_1111_1120 : CertLegacyR2 1111 1120 0 1111 :=
  (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1111_1120_0_200) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1111_1120_200_400) (CertLegacyR2.leaf c2_leg_1111_1120_400_600))) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1111_1120_600_800) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1111_1120_800_1000) (CertLegacyR2.leaf c2_leg_1111_1120_1000_1111))))

private theorem c2_leg_1344_1352_0_200 : checkR2Range 1344 1352 0 200 = true := by decide +kernel
private theorem c2_leg_1344_1352_200_400 : checkR2Range 1344 1352 200 400 = true := by decide +kernel
private theorem c2_leg_1344_1352_400_600 : checkR2Range 1344 1352 400 600 = true := by decide +kernel
private theorem c2_leg_1344_1352_600_800 : checkR2Range 1344 1352 600 800 = true := by decide +kernel
private theorem c2_leg_1344_1352_800_1000 : checkR2Range 1344 1352 800 1000 = true := by decide +kernel
private theorem c2_leg_1344_1352_1000_1200 : checkR2Range 1344 1352 1000 1200 = true := by decide +kernel
private theorem c2_leg_1344_1352_1200_1344 : checkR2Range 1344 1352 1200 1344 = true := by decide +kernel
theorem cert_r2_leg_1344_1352 : CertLegacyR2 1344 1352 0 1344 :=
  (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1344_1352_0_200) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1344_1352_200_400) (CertLegacyR2.leaf c2_leg_1344_1352_400_600))) (CertLegacyR2.join (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1344_1352_600_800) (CertLegacyR2.leaf c2_leg_1344_1352_800_1000)) (CertLegacyR2.join (CertLegacyR2.leaf c2_leg_1344_1352_1000_1200) (CertLegacyR2.leaf c2_leg_1344_1352_1200_1344))))

end Collatz.RiseCapsShort.ChainA022
