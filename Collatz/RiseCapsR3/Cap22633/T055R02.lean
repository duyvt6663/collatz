import Collatz.RiseCapsR3.Cap22633.T055Tab
import Collatz.RiseCapsR3.Cap22633.T054R02

namespace Collatz.RiseCapsR3.Cap22633.T055
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 191 to 209 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 209 to 227 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 227 to 245 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 245 to 263 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 263 to 281 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 281 to 299 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 299 to 317 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 317 to 335 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 335 to 353 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 353 to 371 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 371 to 382 step 8 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 191 382 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T055
