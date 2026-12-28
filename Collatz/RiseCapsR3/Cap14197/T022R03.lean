import Collatz.RiseCapsR3.Cap14197.T022Tab
import Collatz.RiseCapsR3.Cap14197.T021R03

namespace Collatz.RiseCapsR3.Cap14197.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 734 to 752 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 752 to 770 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 770 to 788 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 788 to 806 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 806 to 824 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 824 to 842 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 842 to 860 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 860 to 878 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 878 to 896 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 896 to 914 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 914 to 932 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 932 to 950 step 8 as rPart3_s12

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 950 to 968 step 8 as rPart3_s13

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 968 to 986 step 8 as rPart3_s14

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 986 to 1004 step 8 as rPart3_s15

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 1004 to 1022 step 8 as rPart3_s16

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 1022 to 1040 step 8 as rPart3_s17

r3SideRPart pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 from 1040 to 1056 step 8 as rPart3_s18

theorem rPart3 : CertSideR3 pt 14197 14227 1 384 1791 false 238 140 34 21 6900 5 734 1056 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join rPart3_s17 rPart3_s18))

end Collatz.RiseCapsR3.Cap14197.T022
