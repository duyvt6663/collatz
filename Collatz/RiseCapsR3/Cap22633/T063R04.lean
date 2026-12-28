import Collatz.RiseCapsR3.Cap22633.T063Tab

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 792 to 804 step 3 as rPart4_s1

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 804 to 816 step 3 as rPart4_s2

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 816 to 828 step 3 as rPart4_s3

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 828 to 840 step 3 as rPart4_s4

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 840 to 852 step 3 as rPart4_s5

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 852 to 864 step 3 as rPart4_s6

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 864 to 876 step 3 as rPart4_s7

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 876 to 888 step 3 as rPart4_s8

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 888 to 900 step 3 as rPart4_s9

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 900 to 912 step 3 as rPart4_s10

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 912 to 924 step 3 as rPart4_s11

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 924 to 936 step 3 as rPart4_s12

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 936 to 948 step 3 as rPart4_s13

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 948 to 960 step 3 as rPart4_s14

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 960 to 972 step 3 as rPart4_s15

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 972 to 984 step 3 as rPart4_s16

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 984 to 996 step 3 as rPart4_s17

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 996 to 1008 step 3 as rPart4_s18

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1008 to 1020 step 3 as rPart4_s19

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1020 to 1032 step 3 as rPart4_s20

theorem rPart4 : CertSideR3 pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 792 1032 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)))

end Collatz.RiseCapsR3.Cap22633.T063
