import Collatz.RiseCapsR3.Cap14197.T020Tab
import Collatz.RiseCapsR3.Cap14197.T019R01

namespace Collatz.RiseCapsR3.Cap14197.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 0 to 102 step 37 as rPart1_s1

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 102 to 177 step 37 as rPart1_s2

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 177 to 252 step 37 as rPart1_s3

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 252 to 327 step 37 as rPart1_s4

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 327 to 402 step 37 as rPart1_s5

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 402 to 477 step 37 as rPart1_s6

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 477 to 552 step 37 as rPart1_s7

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 552 to 627 step 37 as rPart1_s8

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 627 to 702 step 37 as rPart1_s9

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 702 to 777 step 37 as rPart1_s10

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 777 to 808 step 37 as rPart1_s11

theorem rPart1 : CertSideR3 pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 0 808 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap14197.T020
