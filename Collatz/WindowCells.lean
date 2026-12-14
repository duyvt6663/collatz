import Collatz.WindowPacked

/-! One closed kernel computation per phase cell. Keep these checks
sequential so that the large temporary integers can be reclaimed. -/
namespace Collatz.Cycles.Window.Packed

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem cell0 : short config cutoff 0 1191647651 4906 = 435960142521 := by
  decide +kernel

theorem cell1 : short config cutoff 1191647651 2600371070 4763 = 498350210276 := by
  decide +kernel

theorem cell2 : short config cutoff 2600371070 4009094489 4773 = 499560036416 := by
  decide +kernel

theorem cell3 : short config cutoff 4009094489 5417817908 4783 = 501958349925 := by
  decide +kernel

theorem cell4 : short config cutoff 5417817908 8018188978 4928 = 937576109608 := by
  decide +kernel

theorem cell5 : short config cutoff 8018188978 9426912397 4749 = 499586086839 := by
  decide +kernel

theorem cell6 : short config cutoff 9426912397 10835635816 4758 = 500358749236 := by
  decide +kernel

theorem cell7 : short config cutoff 10835635816 13436006886 4765 = 926636836991 := by
  decide +kernel

theorem cell8 : short config cutoff 13436006886 14844730305 4807 = 499087641184 := by
  decide +kernel

theorem cell9 : short config cutoff 14844730305 16253453724 4818 = 500737083075 := by
  decide +kernel

theorem cell10 : short config cutoff 16253453724 17662177143 4827 = 500736715610 := by
  decide +kernel

theorem cell11 : short config cutoff 17662177143 20262548213 4865 = 931082390729 := by
  decide +kernel

theorem cell12 : short config cutoff 20262548213 21671271632 4799 = 499805645317 := by
  decide +kernel

theorem cell13 : short config cutoff 21671271632 23079995051 4809 = 501495574291 := by
  decide +kernel

theorem cell14 : short config cutoff 23079995051 25680366121 4839 = 927101685911 := by
  decide +kernel

theorem cell15 : short config cutoff 25680366121 27089089540 4794 = 501681336937 := by
  decide +kernel

theorem cell16 : short config cutoff 27089089540 28497812959 4805 = 502882799372 := by
  decide +kernel

theorem cell17 : short config cutoff 28497812959 29906536378 4816 = 503755608601 := by
  decide +kernel

theorem cell18 : short config cutoff 29906536378 32506907448 4882 = 941345455500 := by
  decide +kernel

theorem cell19 : short config cutoff 32506907448 33915630867 4812 = 506181425898 := by
  decide +kernel

theorem cell20 : short config cutoff 33915630867 35324354286 4822 = 507387870950 := by
  decide +kernel

theorem cell21 : short config cutoff 35324354286 37924725356 4856 = 937306721454 := by
  decide +kernel

theorem cell22 : short config cutoff 37924725356 39333448775 4792 = 505386268878 := by
  decide +kernel

theorem cell23 : short config cutoff 39333448775 40742172194 4803 = 507181823124 := by
  decide +kernel

theorem cell24 : short config cutoff 40742172194 43342543264 4837 = 936526193336 := by
  decide +kernel

theorem cell25 : short config cutoff 43342543264 44751266683 4882 = 500352759476 := by
  decide +kernel

theorem cell26 : short config cutoff 44751266683 46159990102 4892 = 501929685475 := by
  decide +kernel

theorem cell27 : short config cutoff 46159990102 47568713521 4901 = 503400352356 := by
  decide +kernel

theorem cell28 : short config cutoff 47568713521 50169084591 4884 = 933874290292 := by
  decide +kernel

theorem cell29 : short config cutoff 50169084591 51577808010 4866 = 500493008473 := by
  decide +kernel

theorem cell30 : short config cutoff 51577808010 52986531429 4875 = 501949267588 := by
  decide +kernel

theorem cell31 : short config cutoff 52986531429 55586902499 4827 = 919905313929 := by
  decide +kernel

theorem cell32 : short config cutoff 55586902499 56995625918 4879 = 503428547180 := by
  decide +kernel

theorem cell33 : short config cutoff 56995625918 58404349337 4890 = 504963123730 := by
  decide +kernel

theorem cell34 : short config cutoff 58404349337 59813072756 4899 = 504791079282 := by
  decide +kernel

theorem cell35 : short config cutoff 59813072756 62413443826 4877 = 937365969935 := by
  decide +kernel

theorem cell36 : short config cutoff 62413443826 63822167245 4889 = 507198137679 := by
  decide +kernel

theorem cell37 : short config cutoff 63822167245 65230890664 4898 = 507189903068 := by
  decide +kernel

theorem cell38 : short config cutoff 65230890664 67831261734 4854 = 933188438688 := by
  decide +kernel

theorem cell39 : short config cutoff 67831261734 69239985153 4873 = 506437499846 := by
  decide +kernel

theorem cell40 : short config cutoff 69239985153 70648708572 4884 = 508030435112 := by
  decide +kernel

theorem cell41 : short config cutoff 70648708572 72057431991 4895 = 509414452347 := by
  decide +kernel

end Collatz.Cycles.Window.Packed
