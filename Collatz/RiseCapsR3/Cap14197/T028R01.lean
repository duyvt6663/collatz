import Collatz.RiseCapsR3.Cap14197.T028Tab
import Collatz.RiseCapsR3.Cap14197.T027R01

namespace Collatz.RiseCapsR3.Cap14197.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 0 to 56 step 13 as rPart1_s1

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 56 to 79 step 9 as rPart1_s2

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 79 to 97 step 8 as rPart1_s3

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 97 to 115 step 8 as rPart1_s4

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 115 to 133 step 8 as rPart1_s5

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 133 to 151 step 8 as rPart1_s6

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 151 to 169 step 8 as rPart1_s7

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 169 to 187 step 8 as rPart1_s8

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 187 to 205 step 8 as rPart1_s9

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 205 to 223 step 8 as rPart1_s10

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 223 to 241 step 8 as rPart1_s11

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 241 to 259 step 8 as rPart1_s12

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 259 to 277 step 8 as rPart1_s13

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 277 to 295 step 8 as rPart1_s14

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 295 to 313 step 8 as rPart1_s15

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 313 to 331 step 8 as rPart1_s16

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 331 to 345 step 8 as rPart1_s17

theorem rPart1 : CertSideR3 pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 0 345 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) rPart1_s17)

end Collatz.RiseCapsR3.Cap14197.T028
