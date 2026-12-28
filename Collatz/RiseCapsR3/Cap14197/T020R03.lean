import Collatz.RiseCapsR3.Cap14197.T020Tab
import Collatz.RiseCapsR3.Cap14197.T019R03

namespace Collatz.RiseCapsR3.Cap14197.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1590 to 1665 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1665 to 1740 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1740 to 1815 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1815 to 1890 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1890 to 1965 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1965 to 2040 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2040 to 2115 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2115 to 2190 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2190 to 2265 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2265 to 2340 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2340 to 2372 step 37 as rPart3_s11

theorem rPart3 : CertSideR3 pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 1590 2372 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap14197.T020
