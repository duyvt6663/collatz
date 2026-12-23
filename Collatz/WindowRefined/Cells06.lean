import Collatz.WindowRefined.Cells05

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellBRefined21 :
    shortRefined (schemeRefined .b) levelB_refined 62042336466 64731010942 7181 = 1377133340556 := by
  decide +kernel


theorem cellBRefined20 :
    shortRefined (schemeRefined .b) levelB_refined 59353661990 62042336466 7174 = 1373941005708 := by
  decide +kernel


theorem cellBRefined19 :
    shortRefined (schemeRefined .b) levelB_refined 57079296007 59353661990 7021 = 1154570265787 := by
  decide +kernel


theorem cellBRefined18 :
    shortRefined (schemeRefined .b) levelB_refined 54390621531 57079296007 7092 = 1357413065665 := by
  decide +kernel


theorem cellBRefined17 :
    shortRefined (schemeRefined .b) levelB_refined 51701947055 54390621531 7088 = 1356289441445 := by
  decide +kernel


theorem cellBRefined16 :
    shortRefined (schemeRefined .b) levelB_refined 49013272579 51701947055 7084 = 1355272046560 := by
  decide +kernel


theorem cellBRefined15 :
    shortRefined (schemeRefined .b) levelB_refined 44050232120 49013272579 7324 = 2511792630454 := by
  decide +kernel


theorem cellBRefined14 :
    shortRefined (schemeRefined .b) levelB_refined 41361557644 44050232120 7138 = 1364556498779 := by
  decide +kernel


theorem cellBRefined13 :
    shortRefined (schemeRefined .b) levelB_refined 38672883168 41361557644 7134 = 1363953690771 := by
  decide +kernel


theorem cellBRefined12 :
    shortRefined (schemeRefined .b) levelB_refined 35984208692 38672883168 7128 = 1361030001990 := by
  decide +kernel


theorem cellBRefined11 :
    shortRefined (schemeRefined .b) levelB_refined 33709842709 35984208692 7136 = 1164068147294 := by
  decide +kernel


theorem cellBRefined10 :
    shortRefined (schemeRefined .b) levelB_refined 31021168233 33709842709 7191 = 1375808661619 := by
  decide +kernel


theorem cellBRefined9 :
    shortRefined (schemeRefined .b) levelB_refined 28332493757 31021168233 7184 = 1373885778461 := by
  decide +kernel


end Collatz.WindowCeilingRefined
