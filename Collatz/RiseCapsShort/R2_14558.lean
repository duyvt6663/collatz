import Collatz.RiseCapsFastR2

/-!
# In-Kernel 2-Rise Certificate `R2_14558` (`(2, 14558, 14573)`, range `0..14558`)
-/

namespace Collatz.RiseCapsShort.R2_14558

open Collatz.RiseCaps Collatz.RiseCapsFastR2

private theorem c2_14558_14573_0_500 : checkR2Fast28Range 14558 14573 0 500 = true := by decide +kernel
private theorem c2_14558_14573_500_1000 : checkR2Fast28Range 14558 14573 500 1000 = true := by decide +kernel
private theorem c2_14558_14573_1000_1500 : checkR2Fast28Range 14558 14573 1000 1500 = true := by decide +kernel
private theorem c2_14558_14573_1500_2000 : checkR2Fast28Range 14558 14573 1500 2000 = true := by decide +kernel
private theorem c2_14558_14573_2000_2500 : checkR2Fast28Range 14558 14573 2000 2500 = true := by decide +kernel
private theorem c2_14558_14573_2500_3000 : checkR2Fast28Range 14558 14573 2500 3000 = true := by decide +kernel
private theorem c2_14558_14573_3000_3500 : checkR2Fast28Range 14558 14573 3000 3500 = true := by decide +kernel
private theorem c2_14558_14573_3500_4000 : checkR2Fast28Range 14558 14573 3500 4000 = true := by decide +kernel
private theorem c2_14558_14573_4000_4500 : checkR2Fast28Range 14558 14573 4000 4500 = true := by decide +kernel
private theorem c2_14558_14573_4500_5000 : checkR2Fast28Range 14558 14573 4500 5000 = true := by decide +kernel
private theorem c2_14558_14573_5000_5500 : checkR2Fast28Range 14558 14573 5000 5500 = true := by decide +kernel
private theorem c2_14558_14573_5500_6000 : checkR2Fast28Range 14558 14573 5500 6000 = true := by decide +kernel
private theorem c2_14558_14573_6000_6500 : checkR2Fast28Range 14558 14573 6000 6500 = true := by decide +kernel
private theorem c2_14558_14573_6500_7000 : checkR2Fast28Range 14558 14573 6500 7000 = true := by decide +kernel
private theorem c2_14558_14573_7000_7500 : checkR2Fast28Range 14558 14573 7000 7500 = true := by decide +kernel
private theorem c2_14558_14573_7500_8000 : checkR2Fast28Range 14558 14573 7500 8000 = true := by decide +kernel
private theorem c2_14558_14573_8000_8500 : checkR2Fast28Range 14558 14573 8000 8500 = true := by decide +kernel
private theorem c2_14558_14573_8500_9000 : checkR2Fast28Range 14558 14573 8500 9000 = true := by decide +kernel
private theorem c2_14558_14573_9000_9500 : checkR2Fast28Range 14558 14573 9000 9500 = true := by decide +kernel
private theorem c2_14558_14573_9500_10000 : checkR2Fast28Range 14558 14573 9500 10000 = true := by decide +kernel
private theorem c2_14558_14573_10000_10500 : checkR2Fast28Range 14558 14573 10000 10500 = true := by decide +kernel
private theorem c2_14558_14573_10500_11000 : checkR2Fast28Range 14558 14573 10500 11000 = true := by decide +kernel
private theorem c2_14558_14573_11000_11500 : checkR2Fast28Range 14558 14573 11000 11500 = true := by decide +kernel
private theorem c2_14558_14573_11500_12000 : checkR2Fast28Range 14558 14573 11500 12000 = true := by decide +kernel
private theorem c2_14558_14573_12000_12500 : checkR2Fast28Range 14558 14573 12000 12500 = true := by decide +kernel
private theorem c2_14558_14573_12500_13000 : checkR2Fast28Range 14558 14573 12500 13000 = true := by decide +kernel
private theorem c2_14558_14573_13000_13500 : checkR2Fast28Range 14558 14573 13000 13500 = true := by decide +kernel
private theorem c2_14558_14573_13500_14000 : checkR2Fast28Range 14558 14573 13500 14000 = true := by decide +kernel
private theorem c2_14558_14573_14000_14500 : checkR2Fast28Range 14558 14573 14000 14500 = true := by decide +kernel
private theorem c2_14558_14573_14500_14558 : checkR2Fast28Range 14558 14573 14500 14558 = true := by decide +kernel

theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_0_500) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_500_1000) (checkR2Fast28Range_sound c2_14558_14573_1000_1500))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_1500_2000) (checkR2Fast28Range_sound c2_14558_14573_2000_2500)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_2500_3000) (checkR2Fast28Range_sound c2_14558_14573_3000_3500)))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_3500_4000) (checkR2Fast28Range_sound c2_14558_14573_4000_4500)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_4500_5000) (checkR2Fast28Range_sound c2_14558_14573_5000_5500))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_5500_6000) (checkR2Fast28Range_sound c2_14558_14573_6000_6500)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_6500_7000) (checkR2Fast28Range_sound c2_14558_14573_7000_7500))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_7500_8000) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_8000_8500) (checkR2Fast28Range_sound c2_14558_14573_8500_9000))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_9000_9500) (checkR2Fast28Range_sound c2_14558_14573_9500_10000)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_10000_10500) (checkR2Fast28Range_sound c2_14558_14573_10500_11000)))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_11000_11500) (checkR2Fast28Range_sound c2_14558_14573_11500_12000)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_12000_12500) (checkR2Fast28Range_sound c2_14558_14573_12500_13000))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_13000_13500) (checkR2Fast28Range_sound c2_14558_14573_13500_14000)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_14000_14500) (checkR2Fast28Range_sound c2_14558_14573_14500_14558))))))

end Collatz.RiseCapsShort.R2_14558
