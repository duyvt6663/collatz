import Collatz.RiseCapsR3.Cap22633.T068Tab
import Collatz.RiseCapsR3.Cap22633.T068R02

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 451 to 454 step 1 as rPart6_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 454 to 457 step 1 as rPart6_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 457 to 460 step 1 as rPart6_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 460 to 463 step 1 as rPart6_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 463 to 466 step 1 as rPart6_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 466 to 469 step 1 as rPart6_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 469 to 472 step 1 as rPart6_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 472 to 475 step 1 as rPart6_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 475 to 478 step 1 as rPart6_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 478 to 481 step 1 as rPart6_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 481 to 484 step 1 as rPart6_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 484 to 487 step 1 as rPart6_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 487 to 490 step 1 as rPart6_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 490 to 493 step 1 as rPart6_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 493 to 496 step 1 as rPart6_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 496 to 499 step 1 as rPart6_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 499 to 502 step 1 as rPart6_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 502 to 505 step 1 as rPart6_s18

theorem rPart6 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 451 505 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join rPart6_s17 rPart6_s18))

end Collatz.RiseCapsR3.Cap22633.T068
