import Collatz.WindowRefined.Cells03

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellARefined2 :
    shortRefined (schemeRefined .a) levelA_refined 2600371070 4009094489 7115 = 733661762124 := by
  decide +kernel


theorem cellARefined1 :
    shortRefined (schemeRefined .a) levelA_refined 1191647651 2600371070 7105 = 732368034096 := by
  decide +kernel


theorem cellARefined0 :
    shortRefined (schemeRefined .a) levelA_refined 0 1191647651 7088 = 624140156857 := by
  decide +kernel


theorem cellBRefined44 :
    shortRefined (schemeRefined .b) levelB_refined 134839370836 137528045312 7059 = 1330052106464 := by
  decide +kernel


theorem cellBRefined43 :
    shortRefined (schemeRefined .b) levelB_refined 132150696360 134839370836 7058 = 1329779915600 := by
  decide +kernel


theorem cellBRefined42 :
    shortRefined (schemeRefined .b) levelB_refined 129462021884 132150696360 7057 = 1329393827092 := by
  decide +kernel


theorem cellBRefined41 :
    shortRefined (schemeRefined .b) levelB_refined 124498981425 129462021884 7247 = 2459592484932 := by
  decide +kernel


theorem cellBRefined40 :
    shortRefined (schemeRefined .b) levelB_refined 121810306949 124498981425 7122 = 1337064559639 := by
  decide +kernel


theorem cellBRefined39 :
    shortRefined (schemeRefined .b) levelB_refined 119121632473 121810306949 7121 = 1338241632516 := by
  decide +kernel


theorem cellBRefined38 :
    shortRefined (schemeRefined .b) levelB_refined 116432957997 119121632473 7119 = 1338274427949 := by
  decide +kernel


theorem cellBRefined37 :
    shortRefined (schemeRefined .b) levelB_refined 114158592014 116432957997 6916 = 1130874998355 := by
  decide +kernel


theorem cellBRefined36 :
    shortRefined (schemeRefined .b) levelB_refined 111469917538 114158592014 6940 = 1331338035145 := by
  decide +kernel


theorem cellBRefined35 :
    shortRefined (schemeRefined .b) levelB_refined 108781243062 111469917538 6937 = 1329594783718 := by
  decide +kernel


end Collatz.WindowCeilingRefined
