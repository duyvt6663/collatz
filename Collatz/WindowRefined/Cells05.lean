import Collatz.WindowRefined.Cells04

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellBRefined34 :
    shortRefined (schemeRefined .b) levelB_refined 106092568586 108781243062 6934 = 1328485372620 := by
  decide +kernel


theorem cellBRefined33 :
    shortRefined (schemeRefined .b) levelB_refined 101129528127 106092568586 7044 = 2459041216226 := by
  decide +kernel


theorem cellBRefined32 :
    shortRefined (schemeRefined .b) levelB_refined 98440853651 101129528127 6980 = 1336714881620 := by
  decide +kernel


theorem cellBRefined31 :
    shortRefined (schemeRefined .b) levelB_refined 95752179175 98440853651 6977 = 1335576880185 := by
  decide +kernel


theorem cellBRefined30 :
    shortRefined (schemeRefined .b) levelB_refined 90789138716 95752179175 7116 = 2477407445582 := by
  decide +kernel


theorem cellBRefined29 :
    shortRefined (schemeRefined .b) levelB_refined 88100464240 90789138716 7038 = 1344002723331 := by
  decide +kernel


theorem cellBRefined28 :
    shortRefined (schemeRefined .b) levelB_refined 85411789764 88100464240 7035 = 1343809230989 := by
  decide +kernel


theorem cellBRefined27 :
    shortRefined (schemeRefined .b) levelB_refined 82723115288 85411789764 7031 = 1341935641746 := by
  decide +kernel


theorem cellBRefined26 :
    shortRefined (schemeRefined .b) levelB_refined 77760074829 82723115288 7287 = 2513604691384 := by
  decide +kernel


theorem cellBRefined25 :
    shortRefined (schemeRefined .b) levelB_refined 75071400353 77760074829 7128 = 1368210407415 := by
  decide +kernel


theorem cellBRefined24 :
    shortRefined (schemeRefined .b) levelB_refined 72382725877 75071400353 7122 = 1366464486131 := by
  decide +kernel


theorem cellBRefined23 :
    shortRefined (schemeRefined .b) levelB_refined 67419685418 72382725877 7405 = 2546442806620 := by
  decide +kernel


theorem cellBRefined22 :
    shortRefined (schemeRefined .b) levelB_refined 64731010942 67419685418 7187 = 1377395753951 := by
  decide +kernel


end Collatz.WindowCeilingRefined
