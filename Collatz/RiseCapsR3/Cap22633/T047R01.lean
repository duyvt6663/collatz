import Collatz.RiseCapsR3.Cap22633.T047Tab
import Collatz.RiseCapsR3.Cap22633.T046R04

namespace Collatz.RiseCapsR3.Cap22633.T047
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 0 to 18 step 5 as rPart1_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 18 to 36 step 5 as rPart1_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 36 to 54 step 5 as rPart1_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 54 to 72 step 5 as rPart1_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 72 to 90 step 5 as rPart1_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 90 to 108 step 5 as rPart1_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 108 to 126 step 5 as rPart1_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 126 to 144 step 5 as rPart1_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 144 to 162 step 5 as rPart1_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 162 to 180 step 5 as rPart1_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 180 to 198 step 5 as rPart1_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 198 to 216 step 5 as rPart1_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 216 to 234 step 5 as rPart1_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 234 to 252 step 5 as rPart1_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 252 to 270 step 5 as rPart1_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 270 to 288 step 5 as rPart1_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 288 to 306 step 5 as rPart1_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 306 to 324 step 5 as rPart1_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 324 to 342 step 5 as rPart1_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 342 to 352 step 5 as rPart1_s20

theorem rPart1 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 0 352 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)))

end Collatz.RiseCapsR3.Cap22633.T047
