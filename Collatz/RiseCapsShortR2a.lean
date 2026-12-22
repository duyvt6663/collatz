import Collatz.RiseCapsFastR2

/-!
# In-Kernel Short 2-Rise Certificates (`11665` through `97951`)
-/

namespace Collatz.RiseCapsShortR2a

open Collatz.RiseCaps Collatz.RiseCapsFastR2

/-! ### Certificate `(2, 11665, 11686)` -/

private theorem c2_11665_11686_0 : checkR2Fast28Range 11665 11686 0 2000 = true := by decide +kernel
private theorem c2_11665_11686_1 : checkR2Fast28Range 11665 11686 2000 4000 = true := by decide +kernel
private theorem c2_11665_11686_2 : checkR2Fast28Range 11665 11686 4000 6000 = true := by decide +kernel
private theorem c2_11665_11686_3 : checkR2Fast28Range 11665 11686 6000 8000 = true := by decide +kernel
private theorem c2_11665_11686_4 : checkR2Fast28Range 11665 11686 8000 10000 = true := by decide +kernel
private theorem c2_11665_11686_5 : checkR2Fast28Range 11665 11686 10000 11665 = true := by decide +kernel

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 :=
  validRange2_to_valid (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_0) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_1) (checkR2Fast28Range_sound c2_11665_11686_2))) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_3) (validRange2_join (checkR2Fast28Range_sound c2_11665_11686_4) (checkR2Fast28Range_sound c2_11665_11686_5))))

/-! ### Certificate `(2, 14558, 14573)` -/

private theorem c2_14558_14573_0 : checkR2Fast28Range 14558 14573 0 2000 = true := by decide +kernel
private theorem c2_14558_14573_1 : checkR2Fast28Range 14558 14573 2000 4000 = true := by decide +kernel
private theorem c2_14558_14573_2 : checkR2Fast28Range 14558 14573 4000 6000 = true := by decide +kernel
private theorem c2_14558_14573_3 : checkR2Fast28Range 14558 14573 6000 8000 = true := by decide +kernel
private theorem c2_14558_14573_4 : checkR2Fast28Range 14558 14573 8000 10000 = true := by decide +kernel
private theorem c2_14558_14573_5 : checkR2Fast28Range 14558 14573 10000 12000 = true := by decide +kernel
private theorem c2_14558_14573_6 : checkR2Fast28Range 14558 14573 12000 14000 = true := by decide +kernel
private theorem c2_14558_14573_7 : checkR2Fast28Range 14558 14573 14000 14558 = true := by decide +kernel

theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_0) (checkR2Fast28Range_sound c2_14558_14573_1)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_2) (checkR2Fast28Range_sound c2_14558_14573_3))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_4) (checkR2Fast28Range_sound c2_14558_14573_5)) (validRange2_join (checkR2Fast28Range_sound c2_14558_14573_6) (checkR2Fast28Range_sound c2_14558_14573_7))))

/-! ### Certificate `(2, 17985, 18007)` -/

private theorem c2_17985_18007_0 : checkR2Fast28Range 17985 18007 0 2000 = true := by decide +kernel
private theorem c2_17985_18007_1 : checkR2Fast28Range 17985 18007 2000 4000 = true := by decide +kernel
private theorem c2_17985_18007_2 : checkR2Fast28Range 17985 18007 4000 6000 = true := by decide +kernel
private theorem c2_17985_18007_3 : checkR2Fast28Range 17985 18007 6000 8000 = true := by decide +kernel
private theorem c2_17985_18007_4 : checkR2Fast28Range 17985 18007 8000 10000 = true := by decide +kernel
private theorem c2_17985_18007_5 : checkR2Fast28Range 17985 18007 10000 12000 = true := by decide +kernel
private theorem c2_17985_18007_6 : checkR2Fast28Range 17985 18007 12000 14000 = true := by decide +kernel
private theorem c2_17985_18007_7 : checkR2Fast28Range 17985 18007 14000 16000 = true := by decide +kernel
private theorem c2_17985_18007_8 : checkR2Fast28Range 17985 18007 16000 17985 = true := by decide +kernel

theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_0) (checkR2Fast28Range_sound c2_17985_18007_1)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_2) (checkR2Fast28Range_sound c2_17985_18007_3))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_4) (checkR2Fast28Range_sound c2_17985_18007_5)) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_6) (validRange2_join (checkR2Fast28Range_sound c2_17985_18007_7) (checkR2Fast28Range_sound c2_17985_18007_8)))))

/-! ### Certificate `(2, 24305, 24328)` -/

private theorem c2_24305_24328_0 : checkR2Fast28Range 24305 24328 0 2000 = true := by decide +kernel
private theorem c2_24305_24328_1 : checkR2Fast28Range 24305 24328 2000 4000 = true := by decide +kernel
private theorem c2_24305_24328_2 : checkR2Fast28Range 24305 24328 4000 6000 = true := by decide +kernel
private theorem c2_24305_24328_3 : checkR2Fast28Range 24305 24328 6000 8000 = true := by decide +kernel
private theorem c2_24305_24328_4 : checkR2Fast28Range 24305 24328 8000 10000 = true := by decide +kernel
private theorem c2_24305_24328_5 : checkR2Fast28Range 24305 24328 10000 12000 = true := by decide +kernel
private theorem c2_24305_24328_6 : checkR2Fast28Range 24305 24328 12000 14000 = true := by decide +kernel
private theorem c2_24305_24328_7 : checkR2Fast28Range 24305 24328 14000 16000 = true := by decide +kernel
private theorem c2_24305_24328_8 : checkR2Fast28Range 24305 24328 16000 18000 = true := by decide +kernel
private theorem c2_24305_24328_9 : checkR2Fast28Range 24305 24328 18000 20000 = true := by decide +kernel
private theorem c2_24305_24328_10 : checkR2Fast28Range 24305 24328 20000 22000 = true := by decide +kernel
private theorem c2_24305_24328_11 : checkR2Fast28Range 24305 24328 22000 24000 = true := by decide +kernel
private theorem c2_24305_24328_12 : checkR2Fast28Range 24305 24328 24000 24305 = true := by decide +kernel

theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_0) (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_1) (checkR2Fast28Range_sound c2_24305_24328_2))) (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_3) (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_4) (checkR2Fast28Range_sound c2_24305_24328_5)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_6) (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_7) (checkR2Fast28Range_sound c2_24305_24328_8))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_9) (checkR2Fast28Range_sound c2_24305_24328_10)) (validRange2_join (checkR2Fast28Range_sound c2_24305_24328_11) (checkR2Fast28Range_sound c2_24305_24328_12)))))

/-! ### Certificate `(2, 23446, 23458)` -/

private theorem c2_23446_23458_0 : checkR2Fast28Range 23446 23458 0 2000 = true := by decide +kernel
private theorem c2_23446_23458_1 : checkR2Fast28Range 23446 23458 2000 4000 = true := by decide +kernel
private theorem c2_23446_23458_2 : checkR2Fast28Range 23446 23458 4000 6000 = true := by decide +kernel
private theorem c2_23446_23458_3 : checkR2Fast28Range 23446 23458 6000 8000 = true := by decide +kernel
private theorem c2_23446_23458_4 : checkR2Fast28Range 23446 23458 8000 10000 = true := by decide +kernel
private theorem c2_23446_23458_5 : checkR2Fast28Range 23446 23458 10000 12000 = true := by decide +kernel
private theorem c2_23446_23458_6 : checkR2Fast28Range 23446 23458 12000 14000 = true := by decide +kernel
private theorem c2_23446_23458_7 : checkR2Fast28Range 23446 23458 14000 16000 = true := by decide +kernel
private theorem c2_23446_23458_8 : checkR2Fast28Range 23446 23458 16000 18000 = true := by decide +kernel
private theorem c2_23446_23458_9 : checkR2Fast28Range 23446 23458 18000 20000 = true := by decide +kernel
private theorem c2_23446_23458_10 : checkR2Fast28Range 23446 23458 20000 22000 = true := by decide +kernel
private theorem c2_23446_23458_11 : checkR2Fast28Range 23446 23458 22000 23446 = true := by decide +kernel

theorem riseCap_2_23446_23458 : RiseCap.Valid 2 23446 23458 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_0) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_1) (checkR2Fast28Range_sound c2_23446_23458_2))) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_3) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_4) (checkR2Fast28Range_sound c2_23446_23458_5)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_6) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_7) (checkR2Fast28Range_sound c2_23446_23458_8))) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_9) (validRange2_join (checkR2Fast28Range_sound c2_23446_23458_10) (checkR2Fast28Range_sound c2_23446_23458_11)))))

/-! ### Certificate `(2, 37763, 37775)` -/

private theorem c2_37763_37775_0 : checkR2Fast28Range 37763 37775 0 2000 = true := by decide +kernel
private theorem c2_37763_37775_1 : checkR2Fast28Range 37763 37775 2000 4000 = true := by decide +kernel
private theorem c2_37763_37775_2 : checkR2Fast28Range 37763 37775 4000 6000 = true := by decide +kernel
private theorem c2_37763_37775_3 : checkR2Fast28Range 37763 37775 6000 8000 = true := by decide +kernel
private theorem c2_37763_37775_4 : checkR2Fast28Range 37763 37775 8000 10000 = true := by decide +kernel
private theorem c2_37763_37775_5 : checkR2Fast28Range 37763 37775 10000 12000 = true := by decide +kernel
private theorem c2_37763_37775_6 : checkR2Fast28Range 37763 37775 12000 14000 = true := by decide +kernel
private theorem c2_37763_37775_7 : checkR2Fast28Range 37763 37775 14000 16000 = true := by decide +kernel
private theorem c2_37763_37775_8 : checkR2Fast28Range 37763 37775 16000 18000 = true := by decide +kernel
private theorem c2_37763_37775_9 : checkR2Fast28Range 37763 37775 18000 20000 = true := by decide +kernel
private theorem c2_37763_37775_10 : checkR2Fast28Range 37763 37775 20000 22000 = true := by decide +kernel
private theorem c2_37763_37775_11 : checkR2Fast28Range 37763 37775 22000 24000 = true := by decide +kernel
private theorem c2_37763_37775_12 : checkR2Fast28Range 37763 37775 24000 26000 = true := by decide +kernel
private theorem c2_37763_37775_13 : checkR2Fast28Range 37763 37775 26000 28000 = true := by decide +kernel
private theorem c2_37763_37775_14 : checkR2Fast28Range 37763 37775 28000 30000 = true := by decide +kernel
private theorem c2_37763_37775_15 : checkR2Fast28Range 37763 37775 30000 32000 = true := by decide +kernel
private theorem c2_37763_37775_16 : checkR2Fast28Range 37763 37775 32000 34000 = true := by decide +kernel
private theorem c2_37763_37775_17 : checkR2Fast28Range 37763 37775 34000 36000 = true := by decide +kernel
private theorem c2_37763_37775_18 : checkR2Fast28Range 37763 37775 36000 37763 = true := by decide +kernel

theorem riseCap_2_37763_37775 : RiseCap.Valid 2 37763 37775 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_0) (checkR2Fast28Range_sound c2_37763_37775_1)) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_2) (checkR2Fast28Range_sound c2_37763_37775_3))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_4) (checkR2Fast28Range_sound c2_37763_37775_5)) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_6) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_7) (checkR2Fast28Range_sound c2_37763_37775_8))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_9) (checkR2Fast28Range_sound c2_37763_37775_10)) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_11) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_12) (checkR2Fast28Range_sound c2_37763_37775_13)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_14) (checkR2Fast28Range_sound c2_37763_37775_15)) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_16) (validRange2_join (checkR2Fast28Range_sound c2_37763_37775_17) (checkR2Fast28Range_sound c2_37763_37775_18))))))

/-! ### Certificate `(2, 60821, 60836)` -/

private theorem c2_60821_60836_0 : checkR2Fast28Range 60821 60836 0 2000 = true := by decide +kernel
private theorem c2_60821_60836_1 : checkR2Fast28Range 60821 60836 2000 4000 = true := by decide +kernel
private theorem c2_60821_60836_2 : checkR2Fast28Range 60821 60836 4000 6000 = true := by decide +kernel
private theorem c2_60821_60836_3 : checkR2Fast28Range 60821 60836 6000 8000 = true := by decide +kernel
private theorem c2_60821_60836_4 : checkR2Fast28Range 60821 60836 8000 10000 = true := by decide +kernel
private theorem c2_60821_60836_5 : checkR2Fast28Range 60821 60836 10000 12000 = true := by decide +kernel
private theorem c2_60821_60836_6 : checkR2Fast28Range 60821 60836 12000 14000 = true := by decide +kernel
private theorem c2_60821_60836_7 : checkR2Fast28Range 60821 60836 14000 16000 = true := by decide +kernel
private theorem c2_60821_60836_8 : checkR2Fast28Range 60821 60836 16000 18000 = true := by decide +kernel
private theorem c2_60821_60836_9 : checkR2Fast28Range 60821 60836 18000 20000 = true := by decide +kernel
private theorem c2_60821_60836_10 : checkR2Fast28Range 60821 60836 20000 22000 = true := by decide +kernel
private theorem c2_60821_60836_11 : checkR2Fast28Range 60821 60836 22000 24000 = true := by decide +kernel
private theorem c2_60821_60836_12 : checkR2Fast28Range 60821 60836 24000 26000 = true := by decide +kernel
private theorem c2_60821_60836_13 : checkR2Fast28Range 60821 60836 26000 28000 = true := by decide +kernel
private theorem c2_60821_60836_14 : checkR2Fast28Range 60821 60836 28000 30000 = true := by decide +kernel
private theorem c2_60821_60836_15 : checkR2Fast28Range 60821 60836 30000 32000 = true := by decide +kernel
private theorem c2_60821_60836_16 : checkR2Fast28Range 60821 60836 32000 34000 = true := by decide +kernel
private theorem c2_60821_60836_17 : checkR2Fast28Range 60821 60836 34000 36000 = true := by decide +kernel
private theorem c2_60821_60836_18 : checkR2Fast28Range 60821 60836 36000 38000 = true := by decide +kernel
private theorem c2_60821_60836_19 : checkR2Fast28Range 60821 60836 38000 40000 = true := by decide +kernel
private theorem c2_60821_60836_20 : checkR2Fast28Range 60821 60836 40000 42000 = true := by decide +kernel
private theorem c2_60821_60836_21 : checkR2Fast28Range 60821 60836 42000 44000 = true := by decide +kernel
private theorem c2_60821_60836_22 : checkR2Fast28Range 60821 60836 44000 46000 = true := by decide +kernel
private theorem c2_60821_60836_23 : checkR2Fast28Range 60821 60836 46000 48000 = true := by decide +kernel
private theorem c2_60821_60836_24 : checkR2Fast28Range 60821 60836 48000 50000 = true := by decide +kernel
private theorem c2_60821_60836_25 : checkR2Fast28Range 60821 60836 50000 52000 = true := by decide +kernel
private theorem c2_60821_60836_26 : checkR2Fast28Range 60821 60836 52000 54000 = true := by decide +kernel
private theorem c2_60821_60836_27 : checkR2Fast28Range 60821 60836 54000 56000 = true := by decide +kernel
private theorem c2_60821_60836_28 : checkR2Fast28Range 60821 60836 56000 58000 = true := by decide +kernel
private theorem c2_60821_60836_29 : checkR2Fast28Range 60821 60836 58000 60000 = true := by decide +kernel
private theorem c2_60821_60836_30 : checkR2Fast28Range 60821 60836 60000 60821 = true := by decide +kernel

theorem riseCap_2_60821_60836 : RiseCap.Valid 2 60821 60836 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_0) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_1) (checkR2Fast28Range_sound c2_60821_60836_2))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_3) (checkR2Fast28Range_sound c2_60821_60836_4)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_5) (checkR2Fast28Range_sound c2_60821_60836_6)))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_7) (checkR2Fast28Range_sound c2_60821_60836_8)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_9) (checkR2Fast28Range_sound c2_60821_60836_10))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_11) (checkR2Fast28Range_sound c2_60821_60836_12)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_13) (checkR2Fast28Range_sound c2_60821_60836_14))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_15) (checkR2Fast28Range_sound c2_60821_60836_16)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_17) (checkR2Fast28Range_sound c2_60821_60836_18))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_19) (checkR2Fast28Range_sound c2_60821_60836_20)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_21) (checkR2Fast28Range_sound c2_60821_60836_22)))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_23) (checkR2Fast28Range_sound c2_60821_60836_24)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_25) (checkR2Fast28Range_sound c2_60821_60836_26))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_27) (checkR2Fast28Range_sound c2_60821_60836_28)) (validRange2_join (checkR2Fast28Range_sound c2_60821_60836_29) (checkR2Fast28Range_sound c2_60821_60836_30))))))

/-! ### Certificate `(2, 97951, 97965)` -/

private theorem c2_97951_97965_0 : checkR2Fast28Range 97951 97965 0 2000 = true := by decide +kernel
private theorem c2_97951_97965_1 : checkR2Fast28Range 97951 97965 2000 4000 = true := by decide +kernel
private theorem c2_97951_97965_2 : checkR2Fast28Range 97951 97965 4000 6000 = true := by decide +kernel
private theorem c2_97951_97965_3 : checkR2Fast28Range 97951 97965 6000 8000 = true := by decide +kernel
private theorem c2_97951_97965_4 : checkR2Fast28Range 97951 97965 8000 10000 = true := by decide +kernel
private theorem c2_97951_97965_5 : checkR2Fast28Range 97951 97965 10000 12000 = true := by decide +kernel
private theorem c2_97951_97965_6 : checkR2Fast28Range 97951 97965 12000 14000 = true := by decide +kernel
private theorem c2_97951_97965_7 : checkR2Fast28Range 97951 97965 14000 16000 = true := by decide +kernel
private theorem c2_97951_97965_8 : checkR2Fast28Range 97951 97965 16000 18000 = true := by decide +kernel
private theorem c2_97951_97965_9 : checkR2Fast28Range 97951 97965 18000 20000 = true := by decide +kernel
private theorem c2_97951_97965_10 : checkR2Fast28Range 97951 97965 20000 22000 = true := by decide +kernel
private theorem c2_97951_97965_11 : checkR2Fast28Range 97951 97965 22000 24000 = true := by decide +kernel
private theorem c2_97951_97965_12 : checkR2Fast28Range 97951 97965 24000 26000 = true := by decide +kernel
private theorem c2_97951_97965_13 : checkR2Fast28Range 97951 97965 26000 28000 = true := by decide +kernel
private theorem c2_97951_97965_14 : checkR2Fast28Range 97951 97965 28000 30000 = true := by decide +kernel
private theorem c2_97951_97965_15 : checkR2Fast28Range 97951 97965 30000 32000 = true := by decide +kernel
private theorem c2_97951_97965_16 : checkR2Fast28Range 97951 97965 32000 34000 = true := by decide +kernel
private theorem c2_97951_97965_17 : checkR2Fast28Range 97951 97965 34000 36000 = true := by decide +kernel
private theorem c2_97951_97965_18 : checkR2Fast28Range 97951 97965 36000 38000 = true := by decide +kernel
private theorem c2_97951_97965_19 : checkR2Fast28Range 97951 97965 38000 40000 = true := by decide +kernel
private theorem c2_97951_97965_20 : checkR2Fast28Range 97951 97965 40000 42000 = true := by decide +kernel
private theorem c2_97951_97965_21 : checkR2Fast28Range 97951 97965 42000 44000 = true := by decide +kernel
private theorem c2_97951_97965_22 : checkR2Fast28Range 97951 97965 44000 46000 = true := by decide +kernel
private theorem c2_97951_97965_23 : checkR2Fast28Range 97951 97965 46000 48000 = true := by decide +kernel
private theorem c2_97951_97965_24 : checkR2Fast28Range 97951 97965 48000 50000 = true := by decide +kernel
private theorem c2_97951_97965_25 : checkR2Fast28Range 97951 97965 50000 52000 = true := by decide +kernel
private theorem c2_97951_97965_26 : checkR2Fast28Range 97951 97965 52000 54000 = true := by decide +kernel
private theorem c2_97951_97965_27 : checkR2Fast28Range 97951 97965 54000 56000 = true := by decide +kernel
private theorem c2_97951_97965_28 : checkR2Fast28Range 97951 97965 56000 58000 = true := by decide +kernel
private theorem c2_97951_97965_29 : checkR2Fast28Range 97951 97965 58000 60000 = true := by decide +kernel
private theorem c2_97951_97965_30 : checkR2Fast28Range 97951 97965 60000 62000 = true := by decide +kernel
private theorem c2_97951_97965_31 : checkR2Fast28Range 97951 97965 62000 64000 = true := by decide +kernel
private theorem c2_97951_97965_32 : checkR2Fast28Range 97951 97965 64000 66000 = true := by decide +kernel
private theorem c2_97951_97965_33 : checkR2Fast28Range 97951 97965 66000 68000 = true := by decide +kernel
private theorem c2_97951_97965_34 : checkR2Fast28Range 97951 97965 68000 70000 = true := by decide +kernel
private theorem c2_97951_97965_35 : checkR2Fast28Range 97951 97965 70000 72000 = true := by decide +kernel
private theorem c2_97951_97965_36 : checkR2Fast28Range 97951 97965 72000 74000 = true := by decide +kernel
private theorem c2_97951_97965_37 : checkR2Fast28Range 97951 97965 74000 76000 = true := by decide +kernel
private theorem c2_97951_97965_38 : checkR2Fast28Range 97951 97965 76000 78000 = true := by decide +kernel
private theorem c2_97951_97965_39 : checkR2Fast28Range 97951 97965 78000 80000 = true := by decide +kernel
private theorem c2_97951_97965_40 : checkR2Fast28Range 97951 97965 80000 82000 = true := by decide +kernel
private theorem c2_97951_97965_41 : checkR2Fast28Range 97951 97965 82000 84000 = true := by decide +kernel
private theorem c2_97951_97965_42 : checkR2Fast28Range 97951 97965 84000 86000 = true := by decide +kernel
private theorem c2_97951_97965_43 : checkR2Fast28Range 97951 97965 86000 88000 = true := by decide +kernel
private theorem c2_97951_97965_44 : checkR2Fast28Range 97951 97965 88000 90000 = true := by decide +kernel
private theorem c2_97951_97965_45 : checkR2Fast28Range 97951 97965 90000 92000 = true := by decide +kernel
private theorem c2_97951_97965_46 : checkR2Fast28Range 97951 97965 92000 94000 = true := by decide +kernel
private theorem c2_97951_97965_47 : checkR2Fast28Range 97951 97965 94000 96000 = true := by decide +kernel
private theorem c2_97951_97965_48 : checkR2Fast28Range 97951 97965 96000 97951 = true := by decide +kernel

theorem riseCap_2_97951_97965 : RiseCap.Valid 2 97951 97965 :=
  validRange2_to_valid (validRange2_join (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_0) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_1) (checkR2Fast28Range_sound c2_97951_97965_2))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_3) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_4) (checkR2Fast28Range_sound c2_97951_97965_5)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_6) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_7) (checkR2Fast28Range_sound c2_97951_97965_8))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_9) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_10) (checkR2Fast28Range_sound c2_97951_97965_11))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_12) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_13) (checkR2Fast28Range_sound c2_97951_97965_14))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_15) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_16) (checkR2Fast28Range_sound c2_97951_97965_17)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_18) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_19) (checkR2Fast28Range_sound c2_97951_97965_20))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_21) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_22) (checkR2Fast28Range_sound c2_97951_97965_23)))))) (validRange2_join (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_24) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_25) (checkR2Fast28Range_sound c2_97951_97965_26))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_27) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_28) (checkR2Fast28Range_sound c2_97951_97965_29)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_30) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_31) (checkR2Fast28Range_sound c2_97951_97965_32))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_33) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_34) (checkR2Fast28Range_sound c2_97951_97965_35))))) (validRange2_join (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_36) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_37) (checkR2Fast28Range_sound c2_97951_97965_38))) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_39) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_40) (checkR2Fast28Range_sound c2_97951_97965_41)))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_42) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_43) (checkR2Fast28Range_sound c2_97951_97965_44))) (validRange2_join (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_45) (checkR2Fast28Range_sound c2_97951_97965_46)) (validRange2_join (checkR2Fast28Range_sound c2_97951_97965_47) (checkR2Fast28Range_sound c2_97951_97965_48)))))))

end Collatz.RiseCapsShortR2a
