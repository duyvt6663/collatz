import Collatz.RiseCapsR3.Cap22633.T034Tab
import Collatz.RiseCapsR3.Cap22633.T033R02

namespace Collatz.RiseCapsR3.Cap22633.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 922 to 997 step 23 as rPart2_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 997 to 1072 step 23 as rPart2_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1072 to 1147 step 23 as rPart2_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1147 to 1222 step 23 as rPart2_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1222 to 1297 step 23 as rPart2_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1297 to 1372 step 23 as rPart2_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1372 to 1447 step 23 as rPart2_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1447 to 1522 step 23 as rPart2_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1522 to 1597 step 23 as rPart2_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1597 to 1672 step 23 as rPart2_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1672 to 1747 step 23 as rPart2_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1747 to 1822 step 23 as rPart2_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 from 1822 to 1844 step 23 as rPart2_s13

theorem rPart2 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 11206 22268 3 922 1844 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) rPart2_s13))

end Collatz.RiseCapsR3.Cap22633.T034
