import Collatz.RiseCapsR3.Cap14197.T027Tab

namespace Collatz.RiseCapsR3.Cap14197.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 675 to 693 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 693 to 711 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 711 to 729 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 729 to 747 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 747 to 765 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 765 to 783 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 783 to 801 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 801 to 819 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 819 to 837 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 837 to 855 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 855 to 874 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 874 to 896 step 9 as rPart4_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 from 896 to 908 step 11 as rPart4_s13

theorem rPart4 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 6965 13320 7 675 908 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap14197.T027
