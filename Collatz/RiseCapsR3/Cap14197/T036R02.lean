import Collatz.RiseCapsR3.Cap14197.T036Tab
import Collatz.RiseCapsR3.Cap14197.T035R02

namespace Collatz.RiseCapsR3.Cap14197.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 145 to 154 step 4 as rPart2_s1

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 154 to 163 step 4 as rPart2_s2

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 163 to 172 step 4 as rPart2_s3

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 172 to 181 step 4 as rPart2_s4

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 181 to 190 step 4 as rPart2_s5

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 190 to 199 step 4 as rPart2_s6

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 199 to 208 step 4 as rPart2_s7

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 208 to 217 step 4 as rPart2_s8

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 217 to 226 step 4 as rPart2_s9

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 226 to 233 step 4 as rPart2_s10

theorem rPart2 : CertSideR3 pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 145 233 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join rPart2_s9 rPart2_s10))

end Collatz.RiseCapsR3.Cap14197.T036
