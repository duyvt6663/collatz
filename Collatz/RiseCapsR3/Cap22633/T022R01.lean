import Collatz.RiseCapsR3.Cap22633.T022Tab
import Collatz.RiseCapsR3.Cap22633.T021R01

namespace Collatz.RiseCapsR3.Cap22633.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 0 to 612 step 128 as rPart1_s1

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 612 to 1212 step 128 as rPart1_s2

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 1212 to 1812 step 128 as rPart1_s3

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 1812 to 2412 step 128 as rPart1_s4

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 2412 to 3012 step 128 as rPart1_s5

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 3012 to 3612 step 128 as rPart1_s6

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 3612 to 4212 step 128 as rPart1_s7

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 4212 to 4812 step 128 as rPart1_s8

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 4812 to 5412 step 128 as rPart1_s9

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 5412 to 6012 step 128 as rPart1_s10

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 6012 to 6262 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 0 6262 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T022
