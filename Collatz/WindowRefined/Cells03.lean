import Collatz.WindowRefined.Cells02

namespace Collatz.WindowCeilingRefined

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cellARefined15 :
    shortRefined (schemeRefined .a) levelA_refined 25680366121 27089089540 7014 = 718027076389 := by
  decide +kernel


theorem cellARefined14 :
    shortRefined (schemeRefined .a) levelA_refined 23079995051 25680366121 7133 = 1317526530858 := by
  decide +kernel


theorem cellARefined13 :
    shortRefined (schemeRefined .a) levelA_refined 21671271632 23079995051 7037 = 720775788819 := by
  decide +kernel


theorem cellARefined12 :
    shortRefined (schemeRefined .a) levelA_refined 20262548213 21671271632 7032 = 721565703663 := by
  decide +kernel


theorem cellARefined11 :
    shortRefined (schemeRefined .a) levelA_refined 17662177143 20262548213 7186 = 1325551795606 := by
  decide +kernel


theorem cellARefined10 :
    shortRefined (schemeRefined .a) levelA_refined 16253453724 17662177143 7072 = 722283759280 := by
  decide +kernel


theorem cellARefined9 :
    shortRefined (schemeRefined .a) levelA_refined 14844730305 16253453724 7063 = 720844416910 := by
  decide +kernel


theorem cellARefined8 :
    shortRefined (schemeRefined .a) levelA_refined 13436006886 14844730305 7055 = 720776779931 := by
  decide +kernel


theorem cellARefined7 :
    shortRefined (schemeRefined .a) levelA_refined 10835635816 13436006886 7181 = 1334542650989 := by
  decide +kernel


theorem cellARefined6 :
    shortRefined (schemeRefined .a) levelA_refined 9426912397 10835635816 7023 = 723394933439 := by
  decide +kernel


theorem cellARefined5 :
    shortRefined (schemeRefined .a) levelA_refined 8018188978 9426912397 7091 = 734313811839 := by
  decide +kernel


theorem cellARefined4 :
    shortRefined (schemeRefined .a) levelA_refined 5417817908 8018188978 7215 = 1338461664252 := by
  decide +kernel


theorem cellARefined3 :
    shortRefined (schemeRefined .a) levelA_refined 4009094489 5417817908 7125 = 735088271301 := by
  decide +kernel


end Collatz.WindowCeilingRefined
