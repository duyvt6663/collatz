import Collatz.RiseCapsR3.Cap22633.T060Tab
import Collatz.RiseCapsR3.Cap22633.T059R03

namespace Collatz.RiseCapsR3.Cap22633.T060
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 208 to 220 step 3 as rPart2_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 220 to 232 step 3 as rPart2_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 232 to 244 step 3 as rPart2_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 244 to 256 step 3 as rPart2_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 256 to 268 step 3 as rPart2_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 268 to 280 step 3 as rPart2_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 280 to 292 step 3 as rPart2_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 292 to 304 step 3 as rPart2_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 304 to 316 step 3 as rPart2_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 316 to 328 step 3 as rPart2_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 328 to 340 step 3 as rPart2_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 340 to 352 step 3 as rPart2_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 352 to 364 step 3 as rPart2_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 364 to 376 step 3 as rPart2_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 376 to 388 step 3 as rPart2_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 388 to 400 step 3 as rPart2_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 400 to 412 step 3 as rPart2_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 412 to 416 step 3 as rPart2_s18

theorem rPart2 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 208 416 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join rPart2_s17 rPart2_s18))

end Collatz.RiseCapsR3.Cap22633.T060
