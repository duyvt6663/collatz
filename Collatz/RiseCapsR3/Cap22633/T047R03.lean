import Collatz.RiseCapsR3.Cap22633.T047Tab
import Collatz.RiseCapsR3.Cap22633.T046R02

namespace Collatz.RiseCapsR3.Cap22633.T047
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 704 to 722 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 722 to 740 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 740 to 758 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 758 to 776 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 776 to 794 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 794 to 812 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 812 to 830 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 830 to 848 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 848 to 866 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 866 to 884 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 884 to 902 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 902 to 920 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 920 to 938 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 938 to 956 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 956 to 974 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 974 to 992 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 992 to 1010 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1010 to 1028 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1028 to 1046 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 from 1046 to 1056 step 5 as rPart3_s20

theorem rPart3 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 11155 21756 6 704 1056 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)))

end Collatz.RiseCapsR3.Cap22633.T047
