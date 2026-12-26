import Collatz.RiseCapsR3.Cap14197.T036Tab

namespace Collatz.RiseCapsR3.Cap14197.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 0 to 45 step 10 as rPart1_s1

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 45 to 63 step 7 as rPart1_s2

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 63 to 77 step 6 as rPart1_s3

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 77 to 89 step 5 as rPart1_s4

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 89 to 100 step 4 as rPart1_s5

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 100 to 110 step 4 as rPart1_s6

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 110 to 119 step 4 as rPart1_s7

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 119 to 128 step 4 as rPart1_s8

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 128 to 137 step 4 as rPart1_s9

r3SideRPart pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 from 137 to 145 step 4 as rPart1_s10

theorem rPart1 : CertSideR3 pt 14197 14227 6912 1792 1792 true 4190 2451 34 1317 7304 16 0 145 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join rPart1_s9 rPart1_s10))

end Collatz.RiseCapsR3.Cap14197.T036
