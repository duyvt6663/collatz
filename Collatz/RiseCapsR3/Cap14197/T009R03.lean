import Collatz.RiseCapsR3.Cap14197.T009Tab
import Collatz.RiseCapsR3.Cap14197.T008R03

namespace Collatz.RiseCapsR3.Cap14197.T009
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 7957 to 8338 step 128 as rPart3_s1

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 8338 to 8719 step 128 as rPart3_s2

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 8719 to 9100 step 128 as rPart3_s3

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 9100 to 9481 step 128 as rPart3_s4

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 9481 to 9862 step 128 as rPart3_s5

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 9862 to 10243 step 128 as rPart3_s6

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 10243 to 10624 step 128 as rPart3_s7

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 10624 to 11005 step 128 as rPart3_s8

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 11005 to 11386 step 128 as rPart3_s9

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 11386 to 11767 step 128 as rPart3_s10

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 11767 to 11926 step 128 as rPart3_s11

theorem rPart3 : CertSideR3 pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 7957 11926 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap14197.T009
