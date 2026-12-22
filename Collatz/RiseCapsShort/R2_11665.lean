import Collatz.RiseCapsFastR2

/-!
# In-Kernel 2-Rise Certificate `R2_11665` (`(2, 11665, 11686)`, range `0..11665`)
-/

namespace Collatz.RiseCapsShort.R2_11665

open Collatz.RiseCaps Collatz.RiseCapsFastR2

private theorem c2_11665_11686_0_500 : checkR2Fast28Range 11665 11686 0 500 = true := by decide +kernel
private theorem c2_11665_11686_500_1000 : checkR2Fast28Range 11665 11686 500 1000 = true := by decide +kernel
private theorem c2_11665_11686_1000_1500 : checkR2Fast28Range 11665 11686 1000 1500 = true := by decide +kernel
private theorem c2_11665_11686_1500_2000 : checkR2Fast28Range 11665 11686 1500 2000 = true := by decide +kernel
private theorem c2_11665_11686_2000_2500 : checkR2Fast28Range 11665 11686 2000 2500 = true := by decide +kernel
private theorem c2_11665_11686_2500_3000 : checkR2Fast28Range 11665 11686 2500 3000 = true := by decide +kernel
private theorem c2_11665_11686_3000_3500 : checkR2Fast28Range 11665 11686 3000 3500 = true := by decide +kernel
private theorem c2_11665_11686_3500_4000 : checkR2Fast28Range 11665 11686 3500 4000 = true := by decide +kernel
private theorem c2_11665_11686_4000_4500 : checkR2Fast28Range 11665 11686 4000 4500 = true := by decide +kernel
private theorem c2_11665_11686_4500_5000 : checkR2Fast28Range 11665 11686 4500 5000 = true := by decide +kernel
private theorem c2_11665_11686_5000_5500 : checkR2Fast28Range 11665 11686 5000 5500 = true := by decide +kernel
private theorem c2_11665_11686_5500_6000 : checkR2Fast28Range 11665 11686 5500 6000 = true := by decide +kernel
private theorem c2_11665_11686_6000_6500 : checkR2Fast28Range 11665 11686 6000 6500 = true := by decide +kernel
private theorem c2_11665_11686_6500_7000 : checkR2Fast28Range 11665 11686 6500 7000 = true := by decide +kernel
private theorem c2_11665_11686_7000_7500 : checkR2Fast28Range 11665 11686 7000 7500 = true := by decide +kernel
private theorem c2_11665_11686_7500_8000 : checkR2Fast28Range 11665 11686 7500 8000 = true := by decide +kernel
private theorem c2_11665_11686_8000_8500 : checkR2Fast28Range 11665 11686 8000 8500 = true := by decide +kernel
private theorem c2_11665_11686_8500_9000 : checkR2Fast28Range 11665 11686 8500 9000 = true := by decide +kernel
private theorem c2_11665_11686_9000_9500 : checkR2Fast28Range 11665 11686 9000 9500 = true := by decide +kernel
private theorem c2_11665_11686_9500_10000 : checkR2Fast28Range 11665 11686 9500 10000 = true := by decide +kernel
private theorem c2_11665_11686_10000_10500 : checkR2Fast28Range 11665 11686 10000 10500 = true := by decide +kernel
private theorem c2_11665_11686_10500_11000 : checkR2Fast28Range 11665 11686 10500 11000 = true := by decide +kernel
private theorem c2_11665_11686_11000_11500 : checkR2Fast28Range 11665 11686 11000 11500 = true := by decide +kernel
private theorem c2_11665_11686_11500_11665 : checkR2Fast28Range 11665 11686 11500 11665 = true := by decide +kernel

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_0_500) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_500_1000) (checkR2Fast28Range_sound c2_11665_11686_1000_1500))) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_1500_2000) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_2000_2500) (checkR2Fast28Range_sound c2_11665_11686_2500_3000)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_3000_3500) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_3500_4000) (checkR2Fast28Range_sound c2_11665_11686_4000_4500))) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_4500_5000) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_5000_5500) (checkR2Fast28Range_sound c2_11665_11686_5500_6000))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_6000_6500) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_6500_7000) (checkR2Fast28Range_sound c2_11665_11686_7000_7500))) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_7500_8000) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_8000_8500) (checkR2Fast28Range_sound c2_11665_11686_8500_9000)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_9000_9500) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_9500_10000) (checkR2Fast28Range_sound c2_11665_11686_10000_10500))) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_10500_11000) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_11000_11500) (checkR2Fast28Range_sound c2_11665_11686_11500_11665))))))

end Collatz.RiseCapsShort.R2_11665
