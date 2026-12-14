import Collatz.WindowPacked

/-! Kernel checks of the two whole-window counts. The independent
forward recurrence is in experiments/friends/lean-gridstep/whole.py. -/
namespace Collatz.Cycles.Window.Packed.Whole

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def scheme (G : Row) : Scheme := ⟨576,360,4608,18,G,true,true⟩

abbrev levelB : ℕ := 25529 * 2^60

theorem cellB44 : short (scheme .b) levelB 134839370836 137528045312 3982 = 749449294668 := by
  decide +kernel

theorem cellB43 : short (scheme .b) levelB 132150696360 134839370836 3981 = 750503257523 := by
  decide +kernel

theorem cellB42 : short (scheme .b) levelB 129462021884 132150696360 3980 = 750102115646 := by
  decide +kernel

theorem cellB41 : short (scheme .b) levelB 124498981425 129462021884 4086 = 1388975824716 := by
  decide +kernel

theorem cellB40 : short (scheme .b) levelB 121810306949 124498981425 4018 = 755945618506 := by
  decide +kernel

theorem cellB39 : short (scheme .b) levelB 119121632473 121810306949 4016 = 754393272515 := by
  decide +kernel

theorem cellB38 : short (scheme .b) levelB 116432957997 119121632473 4014 = 753886953550 := by
  decide +kernel

theorem cellB37 : short (scheme .b) levelB 114158592014 116432957997 3899 = 636979153991 := by
  decide +kernel

theorem cellB36 : short (scheme .b) levelB 111469917538 114158592014 3915 = 751309560425 := by
  decide +kernel

theorem cellB35 : short (scheme .b) levelB 108781243062 111469917538 3913 = 750561784746 := by
  decide +kernel

theorem cellB34 : short (scheme .b) levelB 106092568586 108781243062 3910 = 748726704918 := by
  decide +kernel

theorem cellB33 : short (scheme .b) levelB 101129528127 106092568586 3971 = 1385268373498 := by
  decide +kernel

theorem cellB32 : short (scheme .b) levelB 98440853651 101129528127 3937 = 753985523796 := by
  decide +kernel

theorem cellB31 : short (scheme .b) levelB 95752179175 98440853651 3935 = 753570324353 := by
  decide +kernel

theorem cellB30 : short (scheme .b) levelB 90789138716 95752179175 4012 = 1395427620243 := by
  decide +kernel

theorem cellB29 : short (scheme .b) levelB 88100464240 90789138716 3970 = 758693367533 := by
  decide +kernel

theorem cellB28 : short (scheme .b) levelB 85411789764 88100464240 3968 = 757589484167 := by
  decide +kernel

theorem cellB27 : short (scheme .b) levelB 82723115288 85411789764 3965 = 757046895297 := by
  decide +kernel

theorem cellB26 : short (scheme .b) levelB 77760074829 82723115288 4108 = 1416876525832 := by
  decide +kernel

theorem cellB25 : short (scheme .b) levelB 75071400353 77760074829 4012 = 768577992096 := by
  decide +kernel

theorem cellB24 : short (scheme .b) levelB 72382725877 75071400353 4009 = 768329892717 := by
  decide +kernel

theorem cellB23 : short (scheme .b) levelB 67419685418 72382725877 4146 = 1424230673705 := by
  decide +kernel

theorem cellB22 : short (scheme .b) levelB 64731010942 67419685418 4046 = 773433751246 := by
  decide +kernel

theorem cellB21 : short (scheme .b) levelB 62042336466 64731010942 4043 = 773760770532 := by
  decide +kernel

theorem cellB20 : short (scheme .b) levelB 59353661990 62042336466 4039 = 773468476413 := by
  decide +kernel

theorem cellB19 : short (scheme .b) levelB 57079296007 59353661990 3946 = 649322275864 := by
  decide +kernel

theorem cellB18 : short (scheme .b) levelB 54390621531 57079296007 3992 = 764584953847 := by
  decide +kernel

theorem cellB17 : short (scheme .b) levelB 51701947055 54390621531 3989 = 762336157637 := by
  decide +kernel

theorem cellB16 : short (scheme .b) levelB 49013272579 51701947055 3987 = 763298310963 := by
  decide +kernel

theorem cellB15 : short (scheme .b) levelB 44050232120 49013272579 4098 = 1410019117405 := by
  decide +kernel

theorem cellB14 : short (scheme .b) levelB 41361557644 44050232120 4017 = 766446474088 := by
  decide +kernel

theorem cellB13 : short (scheme .b) levelB 38672883168 41361557644 4015 = 767205577843 := by
  decide +kernel

theorem cellB12 : short (scheme .b) levelB 35984208692 38672883168 4011 = 765231966996 := by
  decide +kernel

theorem cellB11 : short (scheme .b) levelB 33709842709 35984208692 4015 = 655317124436 := by
  decide +kernel

theorem cellB10 : short (scheme .b) levelB 31021168233 33709842709 4048 = 773780667275 := by
  decide +kernel

theorem cellB9 : short (scheme .b) levelB 28332493757 31021168233 4044 = 771863776833 := by
  decide +kernel

theorem cellB8 : short (scheme .b) levelB 25643819281 28332493757 4040 = 772927931045 := by
  decide +kernel

theorem cellB7 : short (scheme .b) levelB 20680778822 25643819281 4132 = 1431273927013 := by
  decide +kernel

theorem cellB6 : short (scheme .b) levelB 17992104346 20680778822 4059 = 778652313283 := by
  decide +kernel

theorem cellB5 : short (scheme .b) levelB 15303429870 17992104346 4055 = 778561323974 := by
  decide +kernel

theorem cellB4 : short (scheme .b) levelB 10340389411 15303429870 4168 = 1441749225490 := by
  decide +kernel

theorem cellB3 : short (scheme .b) levelB 7651714935 10340389411 4092 = 784033222169 := by
  decide +kernel

theorem cellB2 : short (scheme .b) levelB 4963040459 7651714935 4088 = 783562463996 := by
  decide +kernel

theorem cellB1 : short (scheme .b) levelB 2274365983 4963040459 4082 = 780473190217 := by
  decide +kernel

theorem cellB0 : short (scheme .b) levelB 0 2274365983 3994 = 655703683565 := by
  decide +kernel

abbrev levelA : ℕ := 2159 * 2^60

theorem cellA41 : short (scheme .a) levelA 70648708572 72057431991 3927 = 399351743780 := by
  decide +kernel

theorem cellA40 : short (scheme .a) levelA 69239985153 70648708572 3923 = 399356117184 := by
  decide +kernel

theorem cellA39 : short (scheme .a) levelA 67831261734 69239985153 3919 = 399817503782 := by
  decide +kernel

theorem cellA38 : short (scheme .a) levelA 65230890664 67831261734 3894 = 734882787587 := by
  decide +kernel

theorem cellA37 : short (scheme .a) levelA 63822167245 65230890664 3928 = 400418229827 := by
  decide +kernel

theorem cellA36 : short (scheme .a) levelA 62413443826 63822167245 3924 = 400366869382 := by
  decide +kernel

theorem cellA35 : short (scheme .a) levelA 59813072756 62413443826 3924 = 739498021379 := by
  decide +kernel

theorem cellA34 : short (scheme .a) levelA 58404349337 59813072756 3934 = 399553782659 := by
  decide +kernel

theorem cellA33 : short (scheme .a) levelA 56995625918 58404349337 3931 = 399353691217 := by
  decide +kernel

theorem cellA32 : short (scheme .a) levelA 55586902499 56995625918 3927 = 399587454486 := by
  decide +kernel

theorem cellA31 : short (scheme .a) levelA 52986531429 55586902499 3919 = 740697793316 := by
  decide +kernel

theorem cellA30 : short (scheme .a) levelA 51577808010 52986531429 3911 = 400069645177 := by
  decide +kernel

theorem cellA29 : short (scheme .a) levelA 50169084591 51577808010 3908 = 400687534172 := by
  decide +kernel

theorem cellA28 : short (scheme .a) levelA 47568713521 50169084591 3942 = 742863319677 := by
  decide +kernel

theorem cellA27 : short (scheme .a) levelA 46159990102 47568713521 3946 = 402196262032 := by
  decide +kernel

theorem cellA26 : short (scheme .a) levelA 44751266683 46159990102 3942 = 401875483484 := by
  decide +kernel

theorem cellA25 : short (scheme .a) levelA 43342543264 44751266683 3938 = 402070937317 := by
  decide +kernel

theorem cellA24 : short (scheme .a) levelA 40742172194 43342543264 3893 = 748683589452 := by
  decide +kernel

theorem cellA23 : short (scheme .a) levelA 39333448775 40742172194 3868 = 407715804405 := by
  decide +kernel

theorem cellA22 : short (scheme .a) levelA 37924725356 39333448775 3861 = 406497223227 := by
  decide +kernel

theorem cellA21 : short (scheme .a) levelA 35324354286 37924725356 3899 = 749939702841 := by
  decide +kernel

theorem cellA20 : short (scheme .a) levelA 33915630867 35324354286 3875 = 407899180445 := by
  decide +kernel

theorem cellA19 : short (scheme .a) levelA 32506907448 33915630867 3868 = 405943840253 := by
  decide +kernel

theorem cellA18 : short (scheme .a) levelA 29906536378 32506907448 3927 = 753599377473 := by
  decide +kernel

theorem cellA17 : short (scheme .a) levelA 28497812959 29906536378 3907 = 406690266031 := by
  decide +kernel

theorem cellA16 : short (scheme .a) levelA 27089089540 28497812959 3901 = 405598868682 := by
  decide +kernel

theorem cellA15 : short (scheme .a) levelA 25680366121 27089089540 3895 = 405219737825 := by
  decide +kernel

theorem cellA14 : short (scheme .a) levelA 23079995051 25680366121 3927 = 750126288509 := by
  decide +kernel

theorem cellA13 : short (scheme .a) levelA 21671271632 23079995051 3903 = 406371276833 := by
  decide +kernel

theorem cellA12 : short (scheme .a) levelA 20262548213 21671271632 3898 = 406831945974 := by
  decide +kernel

theorem cellA11 : short (scheme .a) levelA 17662177143 20262548213 3951 = 751416913295 := by
  decide +kernel

theorem cellA10 : short (scheme .a) levelA 16253453724 17662177143 3926 = 407647994342 := by
  decide +kernel

theorem cellA9 : short (scheme .a) levelA 14844730305 16253453724 3921 = 407219962053 := by
  decide +kernel

theorem cellA8 : short (scheme .a) levelA 13436006886 14844730305 3915 = 406638833002 := by
  decide +kernel

theorem cellA7 : short (scheme .a) levelA 10835635816 13436006886 3979 = 754457824126 := by
  decide +kernel

theorem cellA6 : short (scheme .a) levelA 9426912397 10835635816 3886 = 408834178493 := by
  decide +kernel

theorem cellA5 : short (scheme .a) levelA 8018188978 9426912397 3880 = 407946075714 := by
  decide +kernel

theorem cellA4 : short (scheme .a) levelA 5417817908 8018188978 3994 = 754449817719 := by
  decide +kernel

theorem cellA3 : short (scheme .a) levelA 4009094489 5417817908 3984 = 413055311557 := by
  decide +kernel

theorem cellA2 : short (scheme .a) levelA 2600371070 4009094489 3979 = 412525013436 := by
  decide +kernel

theorem cellA1 : short (scheme .a) levelA 1191647651 2600371070 3972 = 410607612413 := by
  decide +kernel

theorem cellA0 : short (scheme .a) levelA 0 1191647651 3950 = 351392241819 := by
  decide +kernel

end Collatz.Cycles.Window.Packed.Whole
