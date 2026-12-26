import Collatz.RiseCapsR3.Cap14197.T032Tab
import Collatz.RiseCapsR3.Cap14197.T032R04

namespace Collatz.RiseCapsR3.Cap14197.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 565 to 575 step 4 as rPart7_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 575 to 585 step 4 as rPart7_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 585 to 595 step 4 as rPart7_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 595 to 606 step 4 as rPart7_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 606 to 617 step 5 as rPart7_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 617 to 628 step 5 as rPart7_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 628 to 640 step 5 as rPart7_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 640 to 652 step 5 as rPart7_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 652 to 665 step 6 as rPart7_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 665 to 679 step 6 as rPart7_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 679 to 694 step 6 as rPart7_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 694 to 710 step 7 as rPart7_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 710 to 727 step 7 as rPart7_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 727 to 746 step 8 as rPart7_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 746 to 768 step 9 as rPart7_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 768 to 794 step 11 as rPart7_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 794 to 829 step 14 as rPart7_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 829 to 1039 step 21 as rPart7_s18

theorem rPart7 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 565 1039 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s1 rPart7_s2) (CertSideR3.join rPart7_s3 rPart7_s4)) (CertSideR3.join (CertSideR3.join rPart7_s5 rPart7_s6) (CertSideR3.join rPart7_s7 rPart7_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s9 rPart7_s10) (CertSideR3.join rPart7_s11 rPart7_s12)) (CertSideR3.join (CertSideR3.join rPart7_s13 rPart7_s14) (CertSideR3.join rPart7_s15 rPart7_s16)))) (CertSideR3.join rPart7_s17 rPart7_s18))

end Collatz.RiseCapsR3.Cap14197.T032
