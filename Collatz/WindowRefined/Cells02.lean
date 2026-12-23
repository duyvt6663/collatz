import Collatz.WindowRefined.Cells01

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellARefined28 :
    shortRefined (schemeRefined .a) levelA_refined 47568713521 50169084591 6992 = 1318749913533 := by
  decide +kernel


theorem cellARefined27 :
    shortRefined (schemeRefined .a) levelA_refined 46159990102 47568713521 6996 = 713714641267 := by
  decide +kernel


theorem cellARefined26 :
    shortRefined (schemeRefined .a) levelA_refined 44751266683 46159990102 6989 = 712572516513 := by
  decide +kernel


theorem cellARefined25 :
    shortRefined (schemeRefined .a) levelA_refined 43342543264 44751266683 6982 = 711396967839 := by
  decide +kernel


theorem cellARefined24 :
    shortRefined (schemeRefined .a) levelA_refined 40742172194 43342543264 6905 = 1327047051590 := by
  decide +kernel


theorem cellARefined23 :
    shortRefined (schemeRefined .a) levelA_refined 39333448775 40742172194 7004 = 721795185331 := by
  decide +kernel


theorem cellARefined22 :
    shortRefined (schemeRefined .a) levelA_refined 37924725356 39333448775 6994 = 720701618988 := by
  decide +kernel


theorem cellARefined21 :
    shortRefined (schemeRefined .a) levelA_refined 35324354286 37924725356 7138 = 1317440857869 := by
  decide +kernel


theorem cellARefined20 :
    shortRefined (schemeRefined .a) levelA_refined 33915630867 35324354286 7023 = 723437206309 := by
  decide +kernel


theorem cellARefined19 :
    shortRefined (schemeRefined .a) levelA_refined 32506907448 33915630867 7014 = 723062550674 := by
  decide +kernel


theorem cellARefined18 :
    shortRefined (schemeRefined .a) levelA_refined 29906536378 32506907448 7197 = 1325803301375 := by
  decide +kernel


theorem cellARefined17 :
    shortRefined (schemeRefined .a) levelA_refined 28497812959 29906536378 7031 = 719114760160 := by
  decide +kernel


theorem cellARefined16 :
    shortRefined (schemeRefined .a) levelA_refined 27089089540 28497812959 7022 = 717751539726 := by
  decide +kernel


end Collatz.WindowCeilingRefined
