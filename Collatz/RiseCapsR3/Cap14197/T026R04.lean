import Collatz.RiseCapsR3.Cap14197.T026Tab

namespace Collatz.RiseCapsR3.Cap14197.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 761 to 779 step 8 as rPart4_s1

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 779 to 797 step 8 as rPart4_s2

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 797 to 815 step 8 as rPart4_s3

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 815 to 833 step 8 as rPart4_s4

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 833 to 851 step 8 as rPart4_s5

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 851 to 869 step 8 as rPart4_s6

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 869 to 887 step 8 as rPart4_s7

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 887 to 905 step 8 as rPart4_s8

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 905 to 923 step 8 as rPart4_s9

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 923 to 941 step 8 as rPart4_s10

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 941 to 959 step 8 as rPart4_s11

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 959 to 977 step 8 as rPart4_s12

r3SideRPart pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 from 977 to 992 step 8 as rPart4_s13

theorem rPart4 : CertSideR3 pt 14197 14227 896 384 1791 false 803 470 34 21 6964 7 761 992 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap14197.T026
