import Collatz.RiseCapsR3.Cap22633.T052Tab
import Collatz.RiseCapsR3.Cap22633.T051R01

namespace Collatz.RiseCapsR3.Cap22633.T052
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 0 to 79 step 19 as rPart1_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 79 to 112 step 13 as rPart1_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 112 to 137 step 11 as rPart1_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 137 to 158 step 9 as rPart1_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 158 to 177 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 177 to 195 step 8 as rPart1_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 195 to 213 step 8 as rPart1_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 213 to 231 step 8 as rPart1_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 231 to 249 step 8 as rPart1_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 249 to 267 step 8 as rPart1_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 from 267 to 284 step 8 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 19 4338 5 0 284 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T052
