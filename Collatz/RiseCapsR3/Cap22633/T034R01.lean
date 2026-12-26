import Collatz.RiseCapsR3.Cap22633.T034Tab
import Collatz.RiseCapsR3.Cap22633.T033R01

namespace Collatz.RiseCapsR3.Cap22633.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 0 to 75 step 37 as rPart1_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 75 to 150 step 37 as rPart1_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 150 to 225 step 37 as rPart1_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 225 to 300 step 37 as rPart1_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 300 to 375 step 37 as rPart1_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 375 to 450 step 37 as rPart1_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 450 to 525 step 37 as rPart1_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 525 to 600 step 37 as rPart1_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 600 to 675 step 37 as rPart1_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 675 to 750 step 37 as rPart1_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 750 to 825 step 37 as rPart1_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 825 to 900 step 37 as rPart1_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 900 to 922 step 37 as rPart1_s13

theorem rPart1 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 0 922 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) rPart1_s13))

end Collatz.RiseCapsR3.Cap22633.T034
