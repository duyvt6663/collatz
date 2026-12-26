import Collatz.RiseCapsR3.Cap22633.T057Tab
import Collatz.RiseCapsR3.Cap22633.T056R01

namespace Collatz.RiseCapsR3.Cap22633.T057
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 0 to 12 step 5 as rPart1_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 12 to 24 step 5 as rPart1_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 24 to 36 step 5 as rPart1_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 36 to 48 step 5 as rPart1_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 48 to 60 step 5 as rPart1_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 60 to 72 step 5 as rPart1_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 72 to 84 step 5 as rPart1_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 84 to 96 step 5 as rPart1_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 96 to 108 step 5 as rPart1_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 108 to 120 step 5 as rPart1_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 120 to 132 step 5 as rPart1_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 132 to 144 step 5 as rPart1_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 144 to 156 step 5 as rPart1_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 156 to 168 step 5 as rPart1_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 168 to 180 step 5 as rPart1_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 180 to 192 step 5 as rPart1_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 192 to 204 step 5 as rPart1_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 204 to 216 step 5 as rPart1_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 216 to 228 step 5 as rPart1_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 228 to 240 step 5 as rPart1_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 240 to 252 step 5 as rPart1_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 252 to 264 step 5 as rPart1_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 264 to 266 step 5 as rPart1_s23

theorem rPart1 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 0 266 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) rPart1_s23)))

end Collatz.RiseCapsR3.Cap22633.T057
