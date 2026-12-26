import Collatz.RiseCapsR3.Cap22633.T060Tab
import Collatz.RiseCapsR3.Cap22633.T060R01

namespace Collatz.RiseCapsR3.Cap22633.T060
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 832 to 844 step 5 as rPart5_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 844 to 856 step 5 as rPart5_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 856 to 868 step 5 as rPart5_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 868 to 880 step 5 as rPart5_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 880 to 892 step 5 as rPart5_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 892 to 904 step 5 as rPart5_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 904 to 916 step 5 as rPart5_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 916 to 928 step 5 as rPart5_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 928 to 940 step 5 as rPart5_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 940 to 952 step 5 as rPart5_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 952 to 964 step 5 as rPart5_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 964 to 976 step 5 as rPart5_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 976 to 988 step 5 as rPart5_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 988 to 1000 step 5 as rPart5_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1000 to 1012 step 5 as rPart5_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1012 to 1024 step 5 as rPart5_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1024 to 1036 step 5 as rPart5_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 from 1036 to 1040 step 5 as rPart5_s18

theorem rPart5 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 10771 20860 8 832 1040 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join rPart5_s17 rPart5_s18))

end Collatz.RiseCapsR3.Cap22633.T060
