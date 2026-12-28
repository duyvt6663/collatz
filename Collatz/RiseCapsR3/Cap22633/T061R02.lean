import Collatz.RiseCapsR3.Cap22633.T061Tab
import Collatz.RiseCapsR3.Cap22633.T060R04

namespace Collatz.RiseCapsR3.Cap22633.T061
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 327 to 339 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 339 to 351 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 351 to 363 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 363 to 375 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 375 to 387 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 387 to 399 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 399 to 411 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 411 to 423 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 423 to 435 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 435 to 447 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 447 to 459 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 459 to 471 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 471 to 483 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 483 to 495 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 495 to 507 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 507 to 519 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 519 to 531 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 531 to 543 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 543 to 555 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 555 to 567 step 5 as rPart2_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 567 to 579 step 5 as rPart2_s21

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 579 to 581 step 5 as rPart2_s22

theorem rPart2 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 327 581 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join rPart2_s21 rPart2_s22)))

end Collatz.RiseCapsR3.Cap22633.T061
