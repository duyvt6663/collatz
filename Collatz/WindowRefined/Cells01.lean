import Collatz.WindowRefined.Defs

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellARefined41 :
    shortRefined (schemeRefined .a) levelA_refined 70648708572 72057431991 6962 = 709061143769 := by
  decide +kernel


theorem cellARefined40 :
    shortRefined (schemeRefined .a) levelA_refined 69239985153 70648708572 6956 = 708860105314 := by
  decide +kernel


theorem cellARefined39 :
    shortRefined (schemeRefined .a) levelA_refined 67831261734 69239985153 6949 = 707918895956 := by
  decide +kernel


theorem cellARefined38 :
    shortRefined (schemeRefined .a) levelA_refined 65230890664 67831261734 6907 = 1302408799396 := by
  decide +kernel


theorem cellARefined37 :
    shortRefined (schemeRefined .a) levelA_refined 63822167245 65230890664 6964 = 709995425516 := by
  decide +kernel


theorem cellARefined36 :
    shortRefined (schemeRefined .a) levelA_refined 62413443826 63822167245 6958 = 709605358077 := by
  decide +kernel


theorem cellARefined35 :
    shortRefined (schemeRefined .a) levelA_refined 59813072756 62413443826 6959 = 1309416820441 := by
  decide +kernel


theorem cellARefined34 :
    shortRefined (schemeRefined .a) levelA_refined 58404349337 59813072756 6976 = 709442154246 := by
  decide +kernel


theorem cellARefined33 :
    shortRefined (schemeRefined .a) levelA_refined 56995625918 58404349337 6969 = 708003452085 := by
  decide +kernel


theorem cellARefined32 :
    shortRefined (schemeRefined .a) levelA_refined 55586902499 56995625918 6963 = 707587127097 := by
  decide +kernel


theorem cellARefined31 :
    shortRefined (schemeRefined .a) levelA_refined 52986531429 55586902499 6952 = 1313664010882 := by
  decide +kernel


theorem cellARefined30 :
    shortRefined (schemeRefined .a) levelA_refined 51577808010 52986531429 6935 = 710590716212 := by
  decide +kernel


theorem cellARefined29 :
    shortRefined (schemeRefined .a) levelA_refined 50169084591 51577808010 6957 = 713620102806 := by
  decide +kernel


end Collatz.WindowCeilingRefined
