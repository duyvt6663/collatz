import Collatz.RiseCapsR3.Cap14197.T004Tab
import Collatz.RiseCapsR3.Cap14197.Cutoffs04

namespace Collatz.RiseCapsR3.Cap14197.T004
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 7956 to 8337 step 128 as rPart3_s1

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 8337 to 8718 step 128 as rPart3_s2

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 8718 to 9099 step 128 as rPart3_s3

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 9099 to 9480 step 128 as rPart3_s4

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 9480 to 9861 step 128 as rPart3_s5

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 9861 to 10242 step 128 as rPart3_s6

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 10242 to 10623 step 128 as rPart3_s7

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 10623 to 11004 step 128 as rPart3_s8

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 11004 to 11385 step 128 as rPart3_s9

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 11385 to 11766 step 128 as rPart3_s10

r3SideRPart pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 from 11766 to 11925 step 128 as rPart3_s11

theorem rPart3 : CertSideR3 pt 14197 14227 8 1 63 false 5 3 32 21 14208 1 7956 11925 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap14197.T004
