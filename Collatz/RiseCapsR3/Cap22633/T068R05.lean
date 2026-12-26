import Collatz.RiseCapsR3.Cap22633.T068Tab
import Collatz.RiseCapsR3.Cap22633.T068R01

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 397 to 400 step 1 as rPart5_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 400 to 403 step 1 as rPart5_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 403 to 406 step 1 as rPart5_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 406 to 409 step 1 as rPart5_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 409 to 412 step 1 as rPart5_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 412 to 415 step 1 as rPart5_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 415 to 418 step 1 as rPart5_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 418 to 421 step 1 as rPart5_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 421 to 424 step 1 as rPart5_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 424 to 427 step 1 as rPart5_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 427 to 430 step 1 as rPart5_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 430 to 433 step 1 as rPart5_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 433 to 436 step 1 as rPart5_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 436 to 439 step 1 as rPart5_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 439 to 442 step 1 as rPart5_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 442 to 445 step 1 as rPart5_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 445 to 448 step 1 as rPart5_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 448 to 451 step 1 as rPart5_s18

theorem rPart5 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 397 451 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join rPart5_s17 rPart5_s18))

end Collatz.RiseCapsR3.Cap22633.T068
