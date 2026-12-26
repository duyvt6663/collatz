import Collatz.RiseCapsR3.Cap14197.T026Tab
import Collatz.RiseCapsR3.Cap14197.T025R03

namespace Collatz.RiseCapsR3.Cap14197.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 529 to 547 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 547 to 565 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 565 to 583 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 583 to 601 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 601 to 619 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 619 to 637 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 637 to 655 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 655 to 673 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 673 to 691 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 691 to 709 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 709 to 727 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 727 to 745 step 8 as rPart3_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 745 to 761 step 8 as rPart3_s13

theorem rPart3 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 529 761 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap14197.T026
