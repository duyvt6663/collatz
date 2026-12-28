import Collatz.RiseCapsR3.Cap14197.T018Tab
import Collatz.RiseCapsR3.Cap14197.T017R02

namespace Collatz.RiseCapsR3.Cap14197.T018
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1177 to 1252 step 37 as rPart2_s1

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1252 to 1327 step 37 as rPart2_s2

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1327 to 1402 step 37 as rPart2_s3

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1402 to 1477 step 37 as rPart2_s4

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1477 to 1552 step 37 as rPart2_s5

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1552 to 1627 step 37 as rPart2_s6

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1627 to 1702 step 37 as rPart2_s7

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1702 to 1777 step 37 as rPart2_s8

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1777 to 1852 step 37 as rPart2_s9

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1852 to 1927 step 37 as rPart2_s10

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 1927 to 2002 step 37 as rPart2_s11

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2002 to 2077 step 37 as rPart2_s12

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2077 to 2152 step 37 as rPart2_s13

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2152 to 2227 step 37 as rPart2_s14

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2227 to 2302 step 37 as rPart2_s15

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 2302 to 2320 step 37 as rPart2_s16

theorem rPart2 : CertSideR3 pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 1177 2320 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16))))

end Collatz.RiseCapsR3.Cap14197.T018
