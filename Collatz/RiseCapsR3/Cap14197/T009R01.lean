import Collatz.RiseCapsR3.Cap14197.T009Tab
import Collatz.RiseCapsR3.Cap14197.T008R01

namespace Collatz.RiseCapsR3.Cap14197.T009
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 0 to 401 step 128 as rPart1_s1

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 401 to 782 step 128 as rPart1_s2

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 782 to 1163 step 128 as rPart1_s3

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 1163 to 1544 step 128 as rPart1_s4

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 1544 to 1925 step 128 as rPart1_s5

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 1925 to 2306 step 128 as rPart1_s6

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 2306 to 2687 step 128 as rPart1_s7

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 2687 to 3068 step 128 as rPart1_s8

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 3068 to 3449 step 128 as rPart1_s9

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 3449 to 3830 step 128 as rPart1_s10

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 3830 to 3988 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 0 3988 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap14197.T009
