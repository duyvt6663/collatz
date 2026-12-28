import Collatz.RiseCapsR3.Cap14197.T036Tab
import Collatz.RiseCapsR3.Cap14197.T035R04

namespace Collatz.RiseCapsR3.Cap14197.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 321 to 330 step 4 as rPart4_s1

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 330 to 339 step 4 as rPart4_s2

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 339 to 348 step 4 as rPart4_s3

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 348 to 357 step 4 as rPart4_s4

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 357 to 366 step 4 as rPart4_s5

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 366 to 375 step 4 as rPart4_s6

theorem rPart4 : CertSideR3 pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 321 375 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join rPart4_s5 rPart4_s6))

end Collatz.RiseCapsR3.Cap14197.T036
