import Collatz.RiseCapsR3.Cap22633.T058Tab
import Collatz.RiseCapsR3.Cap22633.T057R04

namespace Collatz.RiseCapsR3.Cap22633.T058
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 657 to 669 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 669 to 681 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 681 to 693 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 693 to 705 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 705 to 717 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 717 to 729 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 729 to 741 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 741 to 753 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 753 to 765 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 765 to 777 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 777 to 789 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 789 to 801 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 801 to 813 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 813 to 825 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 825 to 837 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 837 to 849 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 849 to 861 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 861 to 873 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 873 to 876 step 5 as rPart4_s19

theorem rPart4 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 657 876 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) rPart4_s19))

end Collatz.RiseCapsR3.Cap22633.T058
