import Collatz.RiseCapsR3.Cap14197.T028Tab
import Collatz.RiseCapsR3.Cap14197.T027R02

namespace Collatz.RiseCapsR3.Cap14197.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 345 to 363 step 8 as rPart2_s1

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 363 to 381 step 8 as rPart2_s2

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 381 to 399 step 8 as rPart2_s3

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 399 to 417 step 8 as rPart2_s4

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 417 to 435 step 8 as rPart2_s5

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 435 to 453 step 8 as rPart2_s6

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 453 to 471 step 8 as rPart2_s7

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 471 to 489 step 8 as rPart2_s8

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 489 to 507 step 8 as rPart2_s9

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 507 to 525 step 8 as rPart2_s10

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 525 to 543 step 8 as rPart2_s11

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 543 to 561 step 8 as rPart2_s12

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 561 to 579 step 8 as rPart2_s13

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 579 to 597 step 8 as rPart2_s14

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 597 to 615 step 8 as rPart2_s15

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 615 to 633 step 8 as rPart2_s16

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 633 to 644 step 8 as rPart2_s17

theorem rPart2 : CertSideR3 pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 345 644 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap14197.T028
