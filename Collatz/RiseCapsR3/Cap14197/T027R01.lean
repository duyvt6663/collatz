import Collatz.RiseCapsR3.Cap14197.T027Tab
import Collatz.RiseCapsR3.Cap14197.T026R01

namespace Collatz.RiseCapsR3.Cap14197.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 0 to 18 step 5 as rPart1_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 18 to 36 step 5 as rPart1_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 36 to 54 step 5 as rPart1_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 54 to 72 step 5 as rPart1_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 72 to 90 step 5 as rPart1_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 90 to 108 step 5 as rPart1_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 108 to 126 step 5 as rPart1_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 126 to 144 step 5 as rPart1_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 144 to 162 step 5 as rPart1_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 162 to 180 step 5 as rPart1_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 180 to 198 step 5 as rPart1_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 198 to 216 step 5 as rPart1_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 216 to 225 step 5 as rPart1_s13

theorem rPart1 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 0 225 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) rPart1_s13))

end Collatz.RiseCapsR3.Cap14197.T027
