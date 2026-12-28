import Collatz.RiseCapsR3.Cap22633.T013Tab
import Collatz.RiseCapsR3.Cap22633.Batch004

namespace Collatz.RiseCapsR3.Cap22633.T013
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 0 to 1050 step 128 as rPart1_s1

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 1050 to 2094 step 128 as rPart1_s2

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 2094 to 3138 step 128 as rPart1_s3

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 3138 to 4182 step 128 as rPart1_s4

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 4182 to 5226 step 128 as rPart1_s5

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 5226 to 6270 step 128 as rPart1_s6

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 6270 to 7314 step 128 as rPart1_s7

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 7314 to 8358 step 128 as rPart1_s8

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 8358 to 9402 step 128 as rPart1_s9

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 9402 to 10446 step 128 as rPart1_s10

r3SideRPart pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 from 10446 to 10877 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 64 1 23 false 37 22 34 22 22588 1 0 10877 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T013
