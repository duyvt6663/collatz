import Collatz.RiseCapsR3.Cap22633.T068Tab
import Collatz.RiseCapsR3.Cap22633.T067R17

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 343 to 346 step 1 as rPart4_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 346 to 349 step 1 as rPart4_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 349 to 352 step 1 as rPart4_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 352 to 355 step 1 as rPart4_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 355 to 358 step 1 as rPart4_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 358 to 361 step 1 as rPart4_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 361 to 364 step 1 as rPart4_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 364 to 367 step 1 as rPart4_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 367 to 370 step 1 as rPart4_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 370 to 373 step 1 as rPart4_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 373 to 376 step 1 as rPart4_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 376 to 379 step 1 as rPart4_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 379 to 382 step 1 as rPart4_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 382 to 385 step 1 as rPart4_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 385 to 388 step 1 as rPart4_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 388 to 391 step 1 as rPart4_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 391 to 394 step 1 as rPart4_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 394 to 397 step 1 as rPart4_s18

theorem rPart4 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 343 397 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap22633.T068
