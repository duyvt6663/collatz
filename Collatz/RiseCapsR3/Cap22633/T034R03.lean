import Collatz.RiseCapsR3.Cap22633.T034Tab
import Collatz.RiseCapsR3.Cap22633.T033R03

namespace Collatz.RiseCapsR3.Cap22633.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1844 to 1919 step 23 as rPart3_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1919 to 1994 step 23 as rPart3_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1994 to 2069 step 23 as rPart3_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2069 to 2144 step 23 as rPart3_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2144 to 2219 step 23 as rPart3_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2219 to 2294 step 23 as rPart3_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2294 to 2369 step 23 as rPart3_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2369 to 2444 step 23 as rPart3_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2444 to 2519 step 23 as rPart3_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2519 to 2594 step 23 as rPart3_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2594 to 2669 step 23 as rPart3_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2669 to 2744 step 23 as rPart3_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 2744 to 2766 step 23 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 1844 2766 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T034
