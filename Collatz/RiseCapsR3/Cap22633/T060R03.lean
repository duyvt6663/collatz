import Collatz.RiseCapsR3.Cap22633.T060Tab
import Collatz.RiseCapsR3.Cap22633.T059R01

namespace Collatz.RiseCapsR3.Cap22633.T060
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 416 to 428 step 3 as rPart3_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 428 to 440 step 3 as rPart3_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 440 to 452 step 3 as rPart3_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 452 to 464 step 3 as rPart3_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 464 to 476 step 3 as rPart3_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 476 to 488 step 3 as rPart3_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 488 to 500 step 3 as rPart3_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 500 to 512 step 3 as rPart3_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 512 to 524 step 3 as rPart3_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 524 to 536 step 3 as rPart3_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 536 to 548 step 3 as rPart3_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 548 to 560 step 3 as rPart3_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 560 to 572 step 3 as rPart3_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 572 to 584 step 3 as rPart3_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 584 to 596 step 3 as rPart3_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 596 to 608 step 3 as rPart3_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 608 to 620 step 3 as rPart3_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 620 to 624 step 3 as rPart3_s18

theorem rPart3 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 416 624 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join rPart3_s17 rPart3_s18))

end Collatz.RiseCapsR3.Cap22633.T060
