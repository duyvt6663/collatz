import Collatz.RiseCapsR3.Cap22633.T043Tab
import Collatz.RiseCapsR3.Cap22633.T042R06

namespace Collatz.RiseCapsR3.Cap22633.T043
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 331 to 349 step 8 as rPart2_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 349 to 367 step 8 as rPart2_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 367 to 385 step 8 as rPart2_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 385 to 403 step 8 as rPart2_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 403 to 421 step 8 as rPart2_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 421 to 439 step 8 as rPart2_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 439 to 457 step 8 as rPart2_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 457 to 475 step 8 as rPart2_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 475 to 493 step 8 as rPart2_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 493 to 511 step 8 as rPart2_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 511 to 529 step 8 as rPart2_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 529 to 547 step 8 as rPart2_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 547 to 565 step 8 as rPart2_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 565 to 583 step 8 as rPart2_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 583 to 601 step 8 as rPart2_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 601 to 619 step 8 as rPart2_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 619 to 637 step 8 as rPart2_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 637 to 655 step 8 as rPart2_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 655 to 662 step 8 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 331 662 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T043
