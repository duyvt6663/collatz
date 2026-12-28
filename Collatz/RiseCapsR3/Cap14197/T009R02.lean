import Collatz.RiseCapsR3.Cap14197.T009Tab
import Collatz.RiseCapsR3.Cap14197.T008R02

namespace Collatz.RiseCapsR3.Cap14197.T009
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 3988 to 4369 step 128 as rPart2_s1

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 4369 to 4750 step 128 as rPart2_s2

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 4750 to 5131 step 128 as rPart2_s3

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 5131 to 5512 step 128 as rPart2_s4

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 5512 to 5893 step 128 as rPart2_s5

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 5893 to 6274 step 128 as rPart2_s6

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 6274 to 6655 step 128 as rPart2_s7

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 6655 to 7036 step 128 as rPart2_s8

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 7036 to 7417 step 128 as rPart2_s9

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 7417 to 7798 step 128 as rPart2_s10

r3SideRPart pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 from 7798 to 7957 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 14197 14227 160 1 63 false 99 58 34 22 14056 1 3988 7957 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap14197.T009
