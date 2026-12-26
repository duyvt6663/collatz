import Collatz.RiseCapsR3.Cap22633.T069Tab
import Collatz.RiseCapsR3.Cap22633.T069R02

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 325 to 329 step 1 as rPart7_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 329 to 333 step 1 as rPart7_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 333 to 337 step 1 as rPart7_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 337 to 341 step 1 as rPart7_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 341 to 345 step 1 as rPart7_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 345 to 349 step 1 as rPart7_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 349 to 353 step 1 as rPart7_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 353 to 357 step 1 as rPart7_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 357 to 361 step 1 as rPart7_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 361 to 365 step 1 as rPart7_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 365 to 369 step 1 as rPart7_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 369 to 373 step 1 as rPart7_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 373 to 377 step 1 as rPart7_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 377 to 381 step 1 as rPart7_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 381 to 385 step 1 as rPart7_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 385 to 389 step 1 as rPart7_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 389 to 393 step 1 as rPart7_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 393 to 397 step 1 as rPart7_s18

theorem rPart7 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 325 397 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s1 rPart7_s2) (CertSideR3.join rPart7_s3 rPart7_s4)) (CertSideR3.join (CertSideR3.join rPart7_s5 rPart7_s6) (CertSideR3.join rPart7_s7 rPart7_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s9 rPart7_s10) (CertSideR3.join rPart7_s11 rPart7_s12)) (CertSideR3.join (CertSideR3.join rPart7_s13 rPart7_s14) (CertSideR3.join rPart7_s15 rPart7_s16)))) (CertSideR3.join rPart7_s17 rPart7_s18))

end Collatz.RiseCapsR3.Cap22633.T069
