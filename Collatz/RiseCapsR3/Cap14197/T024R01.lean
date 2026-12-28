import Collatz.RiseCapsR3.Cap14197.T024Tab
import Collatz.RiseCapsR3.Cap14197.T023R01

namespace Collatz.RiseCapsR3.Cap14197.T024
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 0 to 63 step 15 as rPart1_s1

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 63 to 89 step 10 as rPart1_s2

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 89 to 109 step 8 as rPart1_s3

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 109 to 127 step 8 as rPart1_s4

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 127 to 145 step 8 as rPart1_s5

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 145 to 163 step 8 as rPart1_s6

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 163 to 181 step 8 as rPart1_s7

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 181 to 199 step 8 as rPart1_s8

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 199 to 217 step 8 as rPart1_s9

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 217 to 235 step 8 as rPart1_s10

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 235 to 253 step 8 as rPart1_s11

r3SideRPart pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 from 253 to 259 step 8 as rPart1_s12

theorem rPart1 : CertSideR3 pt 14197 14227 384 384 1791 false 478 280 34 21 6932 8 0 259 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)))

end Collatz.RiseCapsR3.Cap14197.T024
