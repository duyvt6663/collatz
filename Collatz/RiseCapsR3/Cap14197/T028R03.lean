import Collatz.RiseCapsR3.Cap14197.T028Tab
import Collatz.RiseCapsR3.Cap14197.T027R03

namespace Collatz.RiseCapsR3.Cap14197.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 644 to 662 step 8 as rPart3_s1

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 662 to 680 step 8 as rPart3_s2

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 680 to 698 step 8 as rPart3_s3

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 698 to 716 step 8 as rPart3_s4

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 716 to 734 step 8 as rPart3_s5

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 734 to 752 step 8 as rPart3_s6

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 752 to 770 step 8 as rPart3_s7

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 770 to 788 step 8 as rPart3_s8

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 788 to 806 step 8 as rPart3_s9

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 806 to 824 step 8 as rPart3_s10

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 824 to 842 step 8 as rPart3_s11

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 842 to 860 step 8 as rPart3_s12

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 860 to 878 step 8 as rPart3_s13

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 878 to 896 step 8 as rPart3_s14

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 896 to 914 step 8 as rPart3_s15

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 914 to 932 step 8 as rPart3_s16

r3SideRPart pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 from 932 to 943 step 8 as rPart3_s17

theorem rPart3 : CertSideR3 pt 14197 14227 1792 384 1791 false 1368 801 34 21 12424 10 644 943 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap14197.T028
