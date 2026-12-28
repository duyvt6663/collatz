import Collatz.RiseCapsR3.Cap22633.T022Tab
import Collatz.RiseCapsR3.Cap22633.T021R02

namespace Collatz.RiseCapsR3.Cap22633.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 6262 to 6862 step 128 as rPart2_s1

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 6862 to 7462 step 128 as rPart2_s2

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 7462 to 8062 step 128 as rPart2_s3

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 8062 to 8662 step 128 as rPart2_s4

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 8662 to 9262 step 128 as rPart2_s5

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 9262 to 9862 step 128 as rPart2_s6

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 9862 to 10462 step 128 as rPart2_s7

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 10462 to 11062 step 128 as rPart2_s8

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 11062 to 11662 step 128 as rPart2_s9

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 11662 to 12262 step 128 as rPart2_s10

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 12262 to 12512 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 6262 12512 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T022
