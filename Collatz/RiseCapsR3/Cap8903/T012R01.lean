import Collatz.RiseCapsR3.Cap8903.T012Tab

namespace Collatz.RiseCapsR3.Cap8903.T012
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 0 to 198 step 88 as rPart1_s1

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 198 to 375 step 88 as rPart1_s2

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 375 to 552 step 88 as rPart1_s3

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 552 to 729 step 88 as rPart1_s4

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 729 to 906 step 88 as rPart1_s5

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 906 to 1083 step 88 as rPart1_s6

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 1083 to 1260 step 88 as rPart1_s7

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 1260 to 1437 step 88 as rPart1_s8

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 1437 to 1614 step 88 as rPart1_s9

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 1614 to 1791 step 88 as rPart1_s10

r3SideRPart pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 from 1791 to 1860 step 88 as rPart1_s11

theorem rPart1 : CertSideR3 pt 8903 8929 1 24 159 false 12 8 32 21 8921 2 0 1860 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap8903.T012
