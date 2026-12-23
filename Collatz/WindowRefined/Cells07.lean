import Collatz.WindowRefined.Cells06

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellBRefined8 :
    shortRefined (schemeRefined .b) levelB_refined 25643819281 28332493757 7177 = 1372890976279 := by
  decide +kernel


theorem cellBRefined7 :
    shortRefined (schemeRefined .b) levelB_refined 20680778822 25643819281 7409 = 2552316073489 := by
  decide +kernel


theorem cellBRefined6 :
    shortRefined (schemeRefined .b) levelB_refined 17992104346 20680778822 7215 = 1385376270030 := by
  decide +kernel


theorem cellBRefined5 :
    shortRefined (schemeRefined .b) levelB_refined 15303429870 17992104346 7207 = 1383200913111 := by
  decide +kernel


theorem cellBRefined4 :
    shortRefined (schemeRefined .b) levelB_refined 10340389411 15303429870 7472 = 2569109663239 := by
  decide +kernel


theorem cellBRefined3 :
    shortRefined (schemeRefined .b) levelB_refined 7651714935 10340389411 7271 = 1392963206907 := by
  decide +kernel


theorem cellBRefined2 :
    shortRefined (schemeRefined .b) levelB_refined 4963040459 7651714935 7263 = 1392438620213 := by
  decide +kernel


theorem cellBRefined1 :
    shortRefined (schemeRefined .b) levelB_refined 2274365983 4963040459 7255 = 1390798310725 := by
  decide +kernel


theorem cellBRefined0 :
    shortRefined (schemeRefined .b) levelB_refined 0 2274365983 7114 = 1166452417092 := by
  decide +kernel


theorem cellCF41 :
    pairCF level2075 70648708572 72057431991 = (40637882020887103124753000766528, 40483710575779681846808385957744) := by
  decide +kernel


theorem cellCF40 :
    pairCF level2075 69239985153 70648708572 = (39497731967592338001605889469976, 39347704883163076940789594736640) := by
  decide +kernel


theorem cellCF39 :
    pairCF level2075 67831261734 69239985153 = (38406630589493898862723690794072, 38260543117982069890353864025824) := by
  decide +kernel


theorem cellCF38 :
    pairCF level2075 65230890664 67831261734 = (77112977211550533590239292545712, 76817578919865610603077073152422) := by
  decide +kernel


end Collatz.WindowCeilingRefined
