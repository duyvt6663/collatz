import Collatz.RiseCapsR3.Cap14197.T036Tab
import Collatz.RiseCapsR3.Cap14197.T035R03

namespace Collatz.RiseCapsR3.Cap14197.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 233 to 242 step 4 as rPart3_s1

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 242 to 251 step 4 as rPart3_s2

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 251 to 260 step 4 as rPart3_s3

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 260 to 269 step 4 as rPart3_s4

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 269 to 278 step 4 as rPart3_s5

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 278 to 287 step 4 as rPart3_s6

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 287 to 296 step 4 as rPart3_s7

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 296 to 305 step 4 as rPart3_s8

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 305 to 314 step 4 as rPart3_s9

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 314 to 321 step 4 as rPart3_s10

theorem rPart3 : CertSideR3 pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 233 321 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join rPart3_s9 rPart3_s10))

end Collatz.RiseCapsR3.Cap14197.T036
