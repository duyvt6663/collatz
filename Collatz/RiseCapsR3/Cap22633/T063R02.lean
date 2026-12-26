import Collatz.RiseCapsR3.Cap22633.T063Tab
import Collatz.RiseCapsR3.Cap22633.T062R02

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 312 to 324 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 324 to 336 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 336 to 348 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 348 to 360 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 360 to 372 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 372 to 384 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 384 to 396 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 396 to 408 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 408 to 420 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 420 to 432 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 432 to 444 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 444 to 456 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 456 to 468 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 468 to 480 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 480 to 492 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 492 to 504 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 504 to 516 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 516 to 528 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 528 to 540 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 540 to 552 step 5 as rPart2_s20

theorem rPart2 : CertSideR3 pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 312 552 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)))

end Collatz.RiseCapsR3.Cap22633.T063
