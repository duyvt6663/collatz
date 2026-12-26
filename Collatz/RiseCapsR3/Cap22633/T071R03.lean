import Collatz.RiseCapsR3.Cap22633.T071Tab
import Collatz.RiseCapsR3.Cap22633.T070R06

namespace Collatz.RiseCapsR3.Cap22633.T071
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 302 to 308 step 2 as rPart3_s1

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 308 to 314 step 2 as rPart3_s2

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 314 to 320 step 2 as rPart3_s3

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 320 to 326 step 2 as rPart3_s4

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 326 to 332 step 2 as rPart3_s5

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 332 to 338 step 2 as rPart3_s6

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 338 to 344 step 2 as rPart3_s7

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 344 to 350 step 2 as rPart3_s8

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 350 to 356 step 2 as rPart3_s9

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 356 to 362 step 2 as rPart3_s10

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 362 to 368 step 2 as rPart3_s11

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 368 to 374 step 2 as rPart3_s12

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 374 to 380 step 2 as rPart3_s13

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 380 to 386 step 2 as rPart3_s14

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 386 to 392 step 2 as rPart3_s15

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 392 to 398 step 2 as rPart3_s16

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 398 to 404 step 2 as rPart3_s17

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 404 to 410 step 2 as rPart3_s18

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 410 to 411 step 2 as rPart3_s19

theorem rPart3 : CertSideR3 pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 302 411 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) rPart3_s19))

end Collatz.RiseCapsR3.Cap22633.T071
