import Collatz.RiseCapsShort.ChainB065

/-!
# Zero-Mathlib Kernel Certificate `ChainB066` (R2 (37763,37775) part 1/12 (3147 steps))
-/

namespace Collatz.RiseCapsShort.ChainB066

open Collatz.RiseCapsKernel

private theorem c2_37763_p1_0_100 : checkR2Fast28Range 37763 37775 0 100 = true := by decide +kernel
private theorem c2_37763_p1_100_200 : checkR2Fast28Range 37763 37775 100 200 = true := by decide +kernel
private theorem c2_37763_p1_200_300 : checkR2Fast28Range 37763 37775 200 300 = true := by decide +kernel
private theorem c2_37763_p1_300_400 : checkR2Fast28Range 37763 37775 300 400 = true := by decide +kernel
private theorem c2_37763_p1_400_500 : checkR2Fast28Range 37763 37775 400 500 = true := by decide +kernel
private theorem c2_37763_p1_500_600 : checkR2Fast28Range 37763 37775 500 600 = true := by decide +kernel
private theorem c2_37763_p1_600_700 : checkR2Fast28Range 37763 37775 600 700 = true := by decide +kernel
private theorem c2_37763_p1_700_800 : checkR2Fast28Range 37763 37775 700 800 = true := by decide +kernel
private theorem c2_37763_p1_800_900 : checkR2Fast28Range 37763 37775 800 900 = true := by decide +kernel
private theorem c2_37763_p1_900_1000 : checkR2Fast28Range 37763 37775 900 1000 = true := by decide +kernel
private theorem c2_37763_p1_1000_1100 : checkR2Fast28Range 37763 37775 1000 1100 = true := by decide +kernel
private theorem c2_37763_p1_1100_1200 : checkR2Fast28Range 37763 37775 1100 1200 = true := by decide +kernel
private theorem c2_37763_p1_1200_1300 : checkR2Fast28Range 37763 37775 1200 1300 = true := by decide +kernel
private theorem c2_37763_p1_1300_1400 : checkR2Fast28Range 37763 37775 1300 1400 = true := by decide +kernel
private theorem c2_37763_p1_1400_1500 : checkR2Fast28Range 37763 37775 1400 1500 = true := by decide +kernel
private theorem c2_37763_p1_1500_1600 : checkR2Fast28Range 37763 37775 1500 1600 = true := by decide +kernel
private theorem c2_37763_p1_1600_1700 : checkR2Fast28Range 37763 37775 1600 1700 = true := by decide +kernel
private theorem c2_37763_p1_1700_1800 : checkR2Fast28Range 37763 37775 1700 1800 = true := by decide +kernel
private theorem c2_37763_p1_1800_1900 : checkR2Fast28Range 37763 37775 1800 1900 = true := by decide +kernel
private theorem c2_37763_p1_1900_2000 : checkR2Fast28Range 37763 37775 1900 2000 = true := by decide +kernel
private theorem c2_37763_p1_2000_2100 : checkR2Fast28Range 37763 37775 2000 2100 = true := by decide +kernel
private theorem c2_37763_p1_2100_2200 : checkR2Fast28Range 37763 37775 2100 2200 = true := by decide +kernel
private theorem c2_37763_p1_2200_2300 : checkR2Fast28Range 37763 37775 2200 2300 = true := by decide +kernel
private theorem c2_37763_p1_2300_2400 : checkR2Fast28Range 37763 37775 2300 2400 = true := by decide +kernel
private theorem c2_37763_p1_2400_2500 : checkR2Fast28Range 37763 37775 2400 2500 = true := by decide +kernel
private theorem c2_37763_p1_2500_2600 : checkR2Fast28Range 37763 37775 2500 2600 = true := by decide +kernel
private theorem c2_37763_p1_2600_2700 : checkR2Fast28Range 37763 37775 2600 2700 = true := by decide +kernel
private theorem c2_37763_p1_2700_2800 : checkR2Fast28Range 37763 37775 2700 2800 = true := by decide +kernel
private theorem c2_37763_p1_2800_2900 : checkR2Fast28Range 37763 37775 2800 2900 = true := by decide +kernel
private theorem c2_37763_p1_2900_3000 : checkR2Fast28Range 37763 37775 2900 3000 = true := by decide +kernel
private theorem c2_37763_p1_3000_3100 : checkR2Fast28Range 37763 37775 3000 3100 = true := by decide +kernel
private theorem c2_37763_p1_3100_3147 : checkR2Fast28Range 37763 37775 3100 3147 = true := by decide +kernel
theorem cert_r2_37763_p1 : CertRange2 37763 37775 0 3147 :=
  (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_0_100) (CertRange2.leaf c2_37763_p1_100_200)) (CertRange2.join (CertRange2.leaf c2_37763_p1_200_300) (CertRange2.leaf c2_37763_p1_300_400))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_400_500) (CertRange2.leaf c2_37763_p1_500_600)) (CertRange2.join (CertRange2.leaf c2_37763_p1_600_700) (CertRange2.leaf c2_37763_p1_700_800)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_800_900) (CertRange2.leaf c2_37763_p1_900_1000)) (CertRange2.join (CertRange2.leaf c2_37763_p1_1000_1100) (CertRange2.leaf c2_37763_p1_1100_1200))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_1200_1300) (CertRange2.leaf c2_37763_p1_1300_1400)) (CertRange2.join (CertRange2.leaf c2_37763_p1_1400_1500) (CertRange2.leaf c2_37763_p1_1500_1600))))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_1600_1700) (CertRange2.leaf c2_37763_p1_1700_1800)) (CertRange2.join (CertRange2.leaf c2_37763_p1_1800_1900) (CertRange2.leaf c2_37763_p1_1900_2000))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_2000_2100) (CertRange2.leaf c2_37763_p1_2100_2200)) (CertRange2.join (CertRange2.leaf c2_37763_p1_2200_2300) (CertRange2.leaf c2_37763_p1_2300_2400)))) (CertRange2.join (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_2400_2500) (CertRange2.leaf c2_37763_p1_2500_2600)) (CertRange2.join (CertRange2.leaf c2_37763_p1_2600_2700) (CertRange2.leaf c2_37763_p1_2700_2800))) (CertRange2.join (CertRange2.join (CertRange2.leaf c2_37763_p1_2800_2900) (CertRange2.leaf c2_37763_p1_2900_3000)) (CertRange2.join (CertRange2.leaf c2_37763_p1_3000_3100) (CertRange2.leaf c2_37763_p1_3100_3147))))))

end Collatz.RiseCapsShort.ChainB066
