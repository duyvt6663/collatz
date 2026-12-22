import Collatz.RiseCapsFastR2

/-!
# In-Kernel 2-Rise Certificate `R2_17985` (`(2, 17985, 18007)`, range `0..17985`)
-/

namespace Collatz.RiseCapsShort.R2_17985

open Collatz.RiseCaps Collatz.RiseCapsFastR2

private theorem c2_17985_18007_0_500 : checkR2Fast28Range 17985 18007 0 500 = true := by decide +kernel
private theorem c2_17985_18007_500_1000 : checkR2Fast28Range 17985 18007 500 1000 = true := by decide +kernel
private theorem c2_17985_18007_1000_1500 : checkR2Fast28Range 17985 18007 1000 1500 = true := by decide +kernel
private theorem c2_17985_18007_1500_2000 : checkR2Fast28Range 17985 18007 1500 2000 = true := by decide +kernel
private theorem c2_17985_18007_2000_2500 : checkR2Fast28Range 17985 18007 2000 2500 = true := by decide +kernel
private theorem c2_17985_18007_2500_3000 : checkR2Fast28Range 17985 18007 2500 3000 = true := by decide +kernel
private theorem c2_17985_18007_3000_3500 : checkR2Fast28Range 17985 18007 3000 3500 = true := by decide +kernel
private theorem c2_17985_18007_3500_4000 : checkR2Fast28Range 17985 18007 3500 4000 = true := by decide +kernel
private theorem c2_17985_18007_4000_4500 : checkR2Fast28Range 17985 18007 4000 4500 = true := by decide +kernel
private theorem c2_17985_18007_4500_5000 : checkR2Fast28Range 17985 18007 4500 5000 = true := by decide +kernel
private theorem c2_17985_18007_5000_5500 : checkR2Fast28Range 17985 18007 5000 5500 = true := by decide +kernel
private theorem c2_17985_18007_5500_6000 : checkR2Fast28Range 17985 18007 5500 6000 = true := by decide +kernel
private theorem c2_17985_18007_6000_6500 : checkR2Fast28Range 17985 18007 6000 6500 = true := by decide +kernel
private theorem c2_17985_18007_6500_7000 : checkR2Fast28Range 17985 18007 6500 7000 = true := by decide +kernel
private theorem c2_17985_18007_7000_7500 : checkR2Fast28Range 17985 18007 7000 7500 = true := by decide +kernel
private theorem c2_17985_18007_7500_8000 : checkR2Fast28Range 17985 18007 7500 8000 = true := by decide +kernel
private theorem c2_17985_18007_8000_8500 : checkR2Fast28Range 17985 18007 8000 8500 = true := by decide +kernel
private theorem c2_17985_18007_8500_9000 : checkR2Fast28Range 17985 18007 8500 9000 = true := by decide +kernel
private theorem c2_17985_18007_9000_9500 : checkR2Fast28Range 17985 18007 9000 9500 = true := by decide +kernel
private theorem c2_17985_18007_9500_10000 : checkR2Fast28Range 17985 18007 9500 10000 = true := by decide +kernel
private theorem c2_17985_18007_10000_10500 : checkR2Fast28Range 17985 18007 10000 10500 = true := by decide +kernel
private theorem c2_17985_18007_10500_11000 : checkR2Fast28Range 17985 18007 10500 11000 = true := by decide +kernel
private theorem c2_17985_18007_11000_11500 : checkR2Fast28Range 17985 18007 11000 11500 = true := by decide +kernel
private theorem c2_17985_18007_11500_12000 : checkR2Fast28Range 17985 18007 11500 12000 = true := by decide +kernel
private theorem c2_17985_18007_12000_12500 : checkR2Fast28Range 17985 18007 12000 12500 = true := by decide +kernel
private theorem c2_17985_18007_12500_13000 : checkR2Fast28Range 17985 18007 12500 13000 = true := by decide +kernel
private theorem c2_17985_18007_13000_13500 : checkR2Fast28Range 17985 18007 13000 13500 = true := by decide +kernel
private theorem c2_17985_18007_13500_14000 : checkR2Fast28Range 17985 18007 13500 14000 = true := by decide +kernel
private theorem c2_17985_18007_14000_14500 : checkR2Fast28Range 17985 18007 14000 14500 = true := by decide +kernel
private theorem c2_17985_18007_14500_15000 : checkR2Fast28Range 17985 18007 14500 15000 = true := by decide +kernel
private theorem c2_17985_18007_15000_15500 : checkR2Fast28Range 17985 18007 15000 15500 = true := by decide +kernel
private theorem c2_17985_18007_15500_16000 : checkR2Fast28Range 17985 18007 15500 16000 = true := by decide +kernel
private theorem c2_17985_18007_16000_16500 : checkR2Fast28Range 17985 18007 16000 16500 = true := by decide +kernel
private theorem c2_17985_18007_16500_17000 : checkR2Fast28Range 17985 18007 16500 17000 = true := by decide +kernel
private theorem c2_17985_18007_17000_17500 : checkR2Fast28Range 17985 18007 17000 17500 = true := by decide +kernel
private theorem c2_17985_18007_17500_17985 : checkR2Fast28Range 17985 18007 17500 17985 = true := by decide +kernel

theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_0_500) (checkR2Fast28Range_sound c2_17985_18007_500_1000)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_1000_1500) (checkR2Fast28Range_sound c2_17985_18007_1500_2000))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_2000_2500) (checkR2Fast28Range_sound c2_17985_18007_2500_3000)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_3000_3500) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_3500_4000) (checkR2Fast28Range_sound c2_17985_18007_4000_4500))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_4500_5000) (checkR2Fast28Range_sound c2_17985_18007_5000_5500)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_5500_6000) (checkR2Fast28Range_sound c2_17985_18007_6000_6500))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_6500_7000) (checkR2Fast28Range_sound c2_17985_18007_7000_7500)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_7500_8000) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_8000_8500) (checkR2Fast28Range_sound c2_17985_18007_8500_9000)))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_9000_9500) (checkR2Fast28Range_sound c2_17985_18007_9500_10000)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_10000_10500) (checkR2Fast28Range_sound c2_17985_18007_10500_11000))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_11000_11500) (checkR2Fast28Range_sound c2_17985_18007_11500_12000)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_12000_12500) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_12500_13000) (checkR2Fast28Range_sound c2_17985_18007_13000_13500))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_13500_14000) (checkR2Fast28Range_sound c2_17985_18007_14000_14500)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_14500_15000) (checkR2Fast28Range_sound c2_17985_18007_15000_15500))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_15500_16000) (checkR2Fast28Range_sound c2_17985_18007_16000_16500)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_16500_17000) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_17000_17500) (checkR2Fast28Range_sound c2_17985_18007_17500_17985)))))))

end Collatz.RiseCapsShort.R2_17985
