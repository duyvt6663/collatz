import Collatz.RiseCapsFastR2

/-!
# In-Kernel 2-Rise Certificate `R2_60821_Part1` (`(2, 60821, 60836)`, range `0..20274`)
-/

namespace Collatz.RiseCapsShort.R2_60821_Part1

open Collatz.RiseCaps Collatz.RiseCapsFastR2

private theorem c2_60821_60836_0_250 : checkR2Fast28Range 60821 60836 0 250 = true := by decide +kernel
private theorem c2_60821_60836_250_500 : checkR2Fast28Range 60821 60836 250 500 = true := by decide +kernel
private theorem c2_60821_60836_500_750 : checkR2Fast28Range 60821 60836 500 750 = true := by decide +kernel
private theorem c2_60821_60836_750_1000 : checkR2Fast28Range 60821 60836 750 1000 = true := by decide +kernel
private theorem c2_60821_60836_1000_1250 : checkR2Fast28Range 60821 60836 1000 1250 = true := by decide +kernel
private theorem c2_60821_60836_1250_1500 : checkR2Fast28Range 60821 60836 1250 1500 = true := by decide +kernel
private theorem c2_60821_60836_1500_1750 : checkR2Fast28Range 60821 60836 1500 1750 = true := by decide +kernel
private theorem c2_60821_60836_1750_2000 : checkR2Fast28Range 60821 60836 1750 2000 = true := by decide +kernel
private theorem c2_60821_60836_2000_2250 : checkR2Fast28Range 60821 60836 2000 2250 = true := by decide +kernel
private theorem c2_60821_60836_2250_2500 : checkR2Fast28Range 60821 60836 2250 2500 = true := by decide +kernel
private theorem c2_60821_60836_2500_2750 : checkR2Fast28Range 60821 60836 2500 2750 = true := by decide +kernel
private theorem c2_60821_60836_2750_3000 : checkR2Fast28Range 60821 60836 2750 3000 = true := by decide +kernel
private theorem c2_60821_60836_3000_3250 : checkR2Fast28Range 60821 60836 3000 3250 = true := by decide +kernel
private theorem c2_60821_60836_3250_3500 : checkR2Fast28Range 60821 60836 3250 3500 = true := by decide +kernel
private theorem c2_60821_60836_3500_3750 : checkR2Fast28Range 60821 60836 3500 3750 = true := by decide +kernel
private theorem c2_60821_60836_3750_4000 : checkR2Fast28Range 60821 60836 3750 4000 = true := by decide +kernel
private theorem c2_60821_60836_4000_4250 : checkR2Fast28Range 60821 60836 4000 4250 = true := by decide +kernel
private theorem c2_60821_60836_4250_4500 : checkR2Fast28Range 60821 60836 4250 4500 = true := by decide +kernel
private theorem c2_60821_60836_4500_4750 : checkR2Fast28Range 60821 60836 4500 4750 = true := by decide +kernel
private theorem c2_60821_60836_4750_5000 : checkR2Fast28Range 60821 60836 4750 5000 = true := by decide +kernel
private theorem c2_60821_60836_5000_5250 : checkR2Fast28Range 60821 60836 5000 5250 = true := by decide +kernel
private theorem c2_60821_60836_5250_5500 : checkR2Fast28Range 60821 60836 5250 5500 = true := by decide +kernel
private theorem c2_60821_60836_5500_5750 : checkR2Fast28Range 60821 60836 5500 5750 = true := by decide +kernel
private theorem c2_60821_60836_5750_6000 : checkR2Fast28Range 60821 60836 5750 6000 = true := by decide +kernel
private theorem c2_60821_60836_6000_6250 : checkR2Fast28Range 60821 60836 6000 6250 = true := by decide +kernel
private theorem c2_60821_60836_6250_6500 : checkR2Fast28Range 60821 60836 6250 6500 = true := by decide +kernel
private theorem c2_60821_60836_6500_6750 : checkR2Fast28Range 60821 60836 6500 6750 = true := by decide +kernel
private theorem c2_60821_60836_6750_7000 : checkR2Fast28Range 60821 60836 6750 7000 = true := by decide +kernel
private theorem c2_60821_60836_7000_7250 : checkR2Fast28Range 60821 60836 7000 7250 = true := by decide +kernel
private theorem c2_60821_60836_7250_7500 : checkR2Fast28Range 60821 60836 7250 7500 = true := by decide +kernel
private theorem c2_60821_60836_7500_7750 : checkR2Fast28Range 60821 60836 7500 7750 = true := by decide +kernel
private theorem c2_60821_60836_7750_8000 : checkR2Fast28Range 60821 60836 7750 8000 = true := by decide +kernel
private theorem c2_60821_60836_8000_8250 : checkR2Fast28Range 60821 60836 8000 8250 = true := by decide +kernel
private theorem c2_60821_60836_8250_8500 : checkR2Fast28Range 60821 60836 8250 8500 = true := by decide +kernel
private theorem c2_60821_60836_8500_8750 : checkR2Fast28Range 60821 60836 8500 8750 = true := by decide +kernel
private theorem c2_60821_60836_8750_9000 : checkR2Fast28Range 60821 60836 8750 9000 = true := by decide +kernel
private theorem c2_60821_60836_9000_9250 : checkR2Fast28Range 60821 60836 9000 9250 = true := by decide +kernel
private theorem c2_60821_60836_9250_9500 : checkR2Fast28Range 60821 60836 9250 9500 = true := by decide +kernel
private theorem c2_60821_60836_9500_9750 : checkR2Fast28Range 60821 60836 9500 9750 = true := by decide +kernel
private theorem c2_60821_60836_9750_10000 : checkR2Fast28Range 60821 60836 9750 10000 = true := by decide +kernel
private theorem c2_60821_60836_10000_10250 : checkR2Fast28Range 60821 60836 10000 10250 = true := by decide +kernel
private theorem c2_60821_60836_10250_10500 : checkR2Fast28Range 60821 60836 10250 10500 = true := by decide +kernel
private theorem c2_60821_60836_10500_10750 : checkR2Fast28Range 60821 60836 10500 10750 = true := by decide +kernel
private theorem c2_60821_60836_10750_11000 : checkR2Fast28Range 60821 60836 10750 11000 = true := by decide +kernel
private theorem c2_60821_60836_11000_11250 : checkR2Fast28Range 60821 60836 11000 11250 = true := by decide +kernel
private theorem c2_60821_60836_11250_11500 : checkR2Fast28Range 60821 60836 11250 11500 = true := by decide +kernel
private theorem c2_60821_60836_11500_11750 : checkR2Fast28Range 60821 60836 11500 11750 = true := by decide +kernel
private theorem c2_60821_60836_11750_12000 : checkR2Fast28Range 60821 60836 11750 12000 = true := by decide +kernel
private theorem c2_60821_60836_12000_12250 : checkR2Fast28Range 60821 60836 12000 12250 = true := by decide +kernel
private theorem c2_60821_60836_12250_12500 : checkR2Fast28Range 60821 60836 12250 12500 = true := by decide +kernel
private theorem c2_60821_60836_12500_12750 : checkR2Fast28Range 60821 60836 12500 12750 = true := by decide +kernel
private theorem c2_60821_60836_12750_13000 : checkR2Fast28Range 60821 60836 12750 13000 = true := by decide +kernel
private theorem c2_60821_60836_13000_13250 : checkR2Fast28Range 60821 60836 13000 13250 = true := by decide +kernel
private theorem c2_60821_60836_13250_13500 : checkR2Fast28Range 60821 60836 13250 13500 = true := by decide +kernel
private theorem c2_60821_60836_13500_13750 : checkR2Fast28Range 60821 60836 13500 13750 = true := by decide +kernel
private theorem c2_60821_60836_13750_14000 : checkR2Fast28Range 60821 60836 13750 14000 = true := by decide +kernel
private theorem c2_60821_60836_14000_14250 : checkR2Fast28Range 60821 60836 14000 14250 = true := by decide +kernel
private theorem c2_60821_60836_14250_14500 : checkR2Fast28Range 60821 60836 14250 14500 = true := by decide +kernel
private theorem c2_60821_60836_14500_14750 : checkR2Fast28Range 60821 60836 14500 14750 = true := by decide +kernel
private theorem c2_60821_60836_14750_15000 : checkR2Fast28Range 60821 60836 14750 15000 = true := by decide +kernel
private theorem c2_60821_60836_15000_15250 : checkR2Fast28Range 60821 60836 15000 15250 = true := by decide +kernel
private theorem c2_60821_60836_15250_15500 : checkR2Fast28Range 60821 60836 15250 15500 = true := by decide +kernel
private theorem c2_60821_60836_15500_15750 : checkR2Fast28Range 60821 60836 15500 15750 = true := by decide +kernel
private theorem c2_60821_60836_15750_16000 : checkR2Fast28Range 60821 60836 15750 16000 = true := by decide +kernel
private theorem c2_60821_60836_16000_16250 : checkR2Fast28Range 60821 60836 16000 16250 = true := by decide +kernel
private theorem c2_60821_60836_16250_16500 : checkR2Fast28Range 60821 60836 16250 16500 = true := by decide +kernel
private theorem c2_60821_60836_16500_16750 : checkR2Fast28Range 60821 60836 16500 16750 = true := by decide +kernel
private theorem c2_60821_60836_16750_17000 : checkR2Fast28Range 60821 60836 16750 17000 = true := by decide +kernel
private theorem c2_60821_60836_17000_17250 : checkR2Fast28Range 60821 60836 17000 17250 = true := by decide +kernel
private theorem c2_60821_60836_17250_17500 : checkR2Fast28Range 60821 60836 17250 17500 = true := by decide +kernel
private theorem c2_60821_60836_17500_17750 : checkR2Fast28Range 60821 60836 17500 17750 = true := by decide +kernel
private theorem c2_60821_60836_17750_18000 : checkR2Fast28Range 60821 60836 17750 18000 = true := by decide +kernel
private theorem c2_60821_60836_18000_18250 : checkR2Fast28Range 60821 60836 18000 18250 = true := by decide +kernel
private theorem c2_60821_60836_18250_18500 : checkR2Fast28Range 60821 60836 18250 18500 = true := by decide +kernel
private theorem c2_60821_60836_18500_18750 : checkR2Fast28Range 60821 60836 18500 18750 = true := by decide +kernel
private theorem c2_60821_60836_18750_19000 : checkR2Fast28Range 60821 60836 18750 19000 = true := by decide +kernel
private theorem c2_60821_60836_19000_19250 : checkR2Fast28Range 60821 60836 19000 19250 = true := by decide +kernel
private theorem c2_60821_60836_19250_19500 : checkR2Fast28Range 60821 60836 19250 19500 = true := by decide +kernel
private theorem c2_60821_60836_19500_19750 : checkR2Fast28Range 60821 60836 19500 19750 = true := by decide +kernel
private theorem c2_60821_60836_19750_20000 : checkR2Fast28Range 60821 60836 19750 20000 = true := by decide +kernel
private theorem c2_60821_60836_20000_20250 : checkR2Fast28Range 60821 60836 20000 20250 = true := by decide +kernel
private theorem c2_60821_60836_20250_20274 : checkR2Fast28Range 60821 60836 20250 20274 = true := by decide +kernel

theorem range_2_60821_60836_0_20274 : ValidRange2 60821 60836 0 20274 :=
  (validRange2_join (validRange2_join (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_0_250) (checkR2Fast28Range_sound c2_60821_60836_250_500)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_500_750) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_750_1000) (checkR2Fast28Range_sound c2_60821_60836_1000_1250)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_1250_1500) (checkR2Fast28Range_sound c2_60821_60836_1500_1750)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_1750_2000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_2000_2250) (checkR2Fast28Range_sound c2_60821_60836_2250_2500))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_2500_2750) (checkR2Fast28Range_sound c2_60821_60836_2750_3000)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_3000_3250) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_3250_3500) (checkR2Fast28Range_sound c2_60821_60836_3500_3750)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_3750_4000) (checkR2Fast28Range_sound c2_60821_60836_4000_4250)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_4250_4500) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_4500_4750) (checkR2Fast28Range_sound c2_60821_60836_4750_5000)))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_5000_5250) (checkR2Fast28Range_sound c2_60821_60836_5250_5500)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_5500_5750) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_5750_6000) (checkR2Fast28Range_sound c2_60821_60836_6000_6250)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_6250_6500) (checkR2Fast28Range_sound c2_60821_60836_6500_6750)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_6750_7000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_7000_7250) (checkR2Fast28Range_sound c2_60821_60836_7250_7500))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_7500_7750) (checkR2Fast28Range_sound c2_60821_60836_7750_8000)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_8000_8250) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_8250_8500) (checkR2Fast28Range_sound c2_60821_60836_8500_8750)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_8750_9000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_9000_9250) (checkR2Fast28Range_sound c2_60821_60836_9250_9500))) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_9500_9750) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_9750_10000) (checkR2Fast28Range_sound c2_60821_60836_10000_10250))))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_10250_10500) (checkR2Fast28Range_sound c2_60821_60836_10500_10750)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_10750_11000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_11000_11250) (checkR2Fast28Range_sound c2_60821_60836_11250_11500)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_11500_11750) (checkR2Fast28Range_sound c2_60821_60836_11750_12000)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_12000_12250) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_12250_12500) (checkR2Fast28Range_sound c2_60821_60836_12500_12750))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_12750_13000) (checkR2Fast28Range_sound c2_60821_60836_13000_13250)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_13250_13500) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_13500_13750) (checkR2Fast28Range_sound c2_60821_60836_13750_14000)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_14000_14250) (checkR2Fast28Range_sound c2_60821_60836_14250_14500)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_14500_14750) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_14750_15000) (checkR2Fast28Range_sound c2_60821_60836_15000_15250)))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_15250_15500) (checkR2Fast28Range_sound c2_60821_60836_15500_15750)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_15750_16000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_16000_16250) (checkR2Fast28Range_sound c2_60821_60836_16250_16500)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_16500_16750) (checkR2Fast28Range_sound c2_60821_60836_16750_17000)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_17000_17250) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_17250_17500) (checkR2Fast28Range_sound c2_60821_60836_17500_17750))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_17750_18000) (checkR2Fast28Range_sound c2_60821_60836_18000_18250)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_18250_18500) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_18500_18750) (checkR2Fast28Range_sound c2_60821_60836_18750_19000)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_19000_19250) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_19250_19500) (checkR2Fast28Range_sound c2_60821_60836_19500_19750))) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_19750_20000) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_20000_20250) (checkR2Fast28Range_sound c2_60821_60836_20250_20274))))))))

end Collatz.RiseCapsShort.R2_60821_Part1
