import Collatz.RiseCapsR3.Cap22633.T071Tab
import Collatz.RiseCapsR3.Cap22633.T070R05

namespace Collatz.RiseCapsR3.Cap22633.T071
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 411 to 417 step 2 as rPart4_s1

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 417 to 423 step 2 as rPart4_s2

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 423 to 429 step 2 as rPart4_s3

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 429 to 435 step 2 as rPart4_s4

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 435 to 441 step 2 as rPart4_s5

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 441 to 447 step 2 as rPart4_s6

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 447 to 453 step 2 as rPart4_s7

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 453 to 459 step 2 as rPart4_s8

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 459 to 465 step 2 as rPart4_s9

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 465 to 471 step 2 as rPart4_s10

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 471 to 477 step 2 as rPart4_s11

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 477 to 483 step 2 as rPart4_s12

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 483 to 489 step 2 as rPart4_s13

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 489 to 495 step 2 as rPart4_s14

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 495 to 501 step 2 as rPart4_s15

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 501 to 507 step 2 as rPart4_s16

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 507 to 513 step 2 as rPart4_s17

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 513 to 518 step 2 as rPart4_s18

theorem rPart4 : CertSideR3 pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 411 518 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap22633.T071
