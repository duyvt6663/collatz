import Collatz.RiseCapsR3.Cap14197.T018Tab
import Collatz.RiseCapsR3.Cap14197.T017R03

namespace Collatz.RiseCapsR3.Cap14197.T018
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2320 to 2395 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2395 to 2470 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2470 to 2545 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2545 to 2620 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2620 to 2695 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2695 to 2770 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2770 to 2845 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2845 to 2920 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2920 to 2995 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2995 to 3070 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3070 to 3145 step 37 as rPart3_s11

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3145 to 3220 step 37 as rPart3_s12

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3220 to 3295 step 37 as rPart3_s13

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3295 to 3370 step 37 as rPart3_s14

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3370 to 3445 step 37 as rPart3_s15

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3445 to 3463 step 37 as rPart3_s16

theorem rPart3 : CertSideR3 pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 2320 3463 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16))))

end Collatz.RiseCapsR3.Cap14197.T018
