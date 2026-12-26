import Collatz.RiseCapsR3.Cap14197.T008Tab

namespace Collatz.RiseCapsR3.Cap14197.T008
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 7958 to 8339 step 128 as rPart3_s1

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 8339 to 8720 step 128 as rPart3_s2

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 8720 to 9101 step 128 as rPart3_s3

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 9101 to 9482 step 128 as rPart3_s4

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 9482 to 9863 step 128 as rPart3_s5

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 9863 to 10244 step 128 as rPart3_s6

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 10244 to 10625 step 128 as rPart3_s7

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 10625 to 11006 step 128 as rPart3_s8

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 11006 to 11387 step 128 as rPart3_s9

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 11387 to 11768 step 128 as rPart3_s10

r3SideRPart pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 from 11768 to 11927 step 128 as rPart3_s11

theorem rPart3 : CertSideR3 pt 14197 14227 64 1 63 false 38 23 34 22 14152 1 7958 11927 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap14197.T008
