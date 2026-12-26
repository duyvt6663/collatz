import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap3499.T010Tab

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap3499.T007
noncomputable def pt : R3Table :=
  r3Table% 3499 3519 160 383 0 1 96 57 29 1 3358 97 1 19 17 "1fdb787f02a10002;b4997f5039f000a;1f2cb746042f0002;1d15bd8c07dd0003;16947c2508b00012;1874b3d908eb0002;1b5d9b360b090012;10c459b60c830006"
r3SideRPart pt 3499 3519 160 1 23 false 96 57 29 19 3358 1 from 0 to 1051 step 128 as rSeg1_s1
r3SideRPart pt 3499 3519 160 1 23 false 96 57 29 19 3358 1 from 1051 to 2095 step 128 as rSeg1_s2
r3SideRPart pt 3499 3519 160 1 23 false 96 57 29 19 3358 1 from 2095 to 3139 step 128 as rSeg1_s3
r3SideRPart pt 3499 3519 160 1 23 false 96 57 29 19 3358 1 from 3139 to 3340 step 128 as rSeg1_s4
theorem rSeg1 : CertSideR3 pt 3499 3519 160 1 23 false 96 57 29 19 3358 1 0 3340 :=
  (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4))
r3SideLPart pt 3499 3519 160 383 false 1 96 57 29 1 3358 97 1 3358 from 0 to 35 step 41 as lPart1
end Collatz.RiseCapsR3.Cap3499.T007

namespace Collatz.RiseCapsR3.Cap3499.T008
noncomputable def pt : R3Table :=
  r3Table% 3499 3519 384 2687 0 1 235 138 32 1 3134 236 1 19 18 "4bad0bf7018a0011;2fdf97ff03330001;46c4d18b04110007;1e09098704430011;1f7ba579055f000d;c49f3c1105fe0003;cdc0e3bf060e0013;96317d10832000a;d9131ad408ea000a;c4950a09360014;619139220a7a0001;be8e187a0be10013;c3dc49e10c020011"
r3SideRPart pt 3499 3519 384 1 23 false 235 138 32 21 3134 1 from 0 to 1051 step 128 as rSeg1_s1
r3SideRPart pt 3499 3519 384 1 23 false 235 138 32 21 3134 1 from 1051 to 2095 step 128 as rSeg1_s2
r3SideRPart pt 3499 3519 384 1 23 false 235 138 32 21 3134 1 from 2095 to 3114 step 128 as rSeg1_s3
theorem rSeg1 : CertSideR3 pt 3499 3519 384 1 23 false 235 138 32 21 3134 1 0 3114 :=
  (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) rSeg1_s3)
r3SideLPart pt 3499 3519 384 2687 false 1 235 138 32 1 3134 236 1 3134 from 0 to 14 step 6 as lPart1
end Collatz.RiseCapsR3.Cap3499.T008

namespace Collatz.RiseCapsR3.Cap3499.T011
noncomputable def pt : R3Table :=
  r3Table% 3499 3519 384 2687 0 24 249 146 34 1 3134 250 1 19 18 "1496f1b0600640036;108507c96009c0022;9c69479700b6006e;af2e401f00b7009b;35a4c6f500b7009f;19a2a570e00bd0061;928fbb0600c6009f;1b8a2016801390043;9aa66b0b01410021;842914c01600065;399170984018b0023;180ced7f4018f007e;212b5c94c01b90025;1d4dbdb6301b9006c;12f4668b201c60038;3d4cb14d301cc0090;13314a3630220005f;10b3e62c2026b007f;34e1dc7e102b10054;3078eaddb02cd008f;3c910546002f70082;21820c226036b001b;38414fe2703a7004e;f467fad103b20044;353087d0003cf0036;3eb79b713043c0079;561f26f204480034;a0cfdc110449005a;2ecaf25a2047c007c;83ac0a440485001a;13a4f668604ea0068;6e6d601d04f90072;3c2942cbb05240078;194ffc83b0553004e;99983f350590007b;2f0dc25400593002e;2bbe388ea05a40036;1de9299c05d1006e;103ab7ae060f003c;1929d4860062c0048;232d659cd06730029;a0d26de40705006a;f072316d07090038;2fbd937ff0729005c;b61f46ce07350080;12ee34a8f07970037;33277794b079a009a;1e25fb49707aa005e;39d5a3e3e07ab006e;113cc336e07fd005b;10c71770c08940026;12ee1772f08970064;3fa82493308c10028;268a4c4ba092a003e;215befabc093e0075;1325f93a70944006e;22b67d60b09510035;dea2047e096f0021;28c212f4e0990003b;e6d87dc809fa009a;292d647f80a070062;85c24fe00a45003d;1be9b32200a6f0029;10861d2360a82009f;22335e4e90ace003f;589506ef0ad30041;3384f2a840b200098;dc6919f40b47004a;191e2539c0b4a007f;1457a3de40b51003a;9515b9a20b530046;3c4fa95a0b550075;63d58ca60b73008e;219dbccca0bce0084"
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 0 to 219 step 88 as rSeg1_s1
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 219 to 396 step 88 as rSeg1_s2
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 396 to 573 step 88 as rSeg1_s3
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 573 to 750 step 88 as rSeg1_s4
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 750 to 927 step 88 as rSeg1_s5
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 927 to 1104 step 88 as rSeg1_s6
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1104 to 1281 step 88 as rSeg1_s7
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1281 to 1458 step 88 as rSeg1_s8
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1458 to 1635 step 88 as rSeg1_s9
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1635 to 1812 step 88 as rSeg1_s10
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1812 to 1989 step 88 as rSeg1_s11
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 1989 to 2166 step 88 as rSeg1_s12
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 2166 to 2343 step 88 as rSeg1_s13
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 2343 to 2520 step 88 as rSeg1_s14
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 2520 to 2697 step 88 as rSeg1_s15
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 2697 to 2874 step 88 as rSeg1_s16
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 2874 to 3051 step 88 as rSeg1_s17
r3SideRPart pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 from 3051 to 3113 step 88 as rSeg1_s18
theorem rSeg1 : CertSideR3 pt 3499 3519 384 24 159 false 249 146 34 22 3134 1 0 3113 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s9 rSeg1_s10) (CertSideR3.join rSeg1_s11 rSeg1_s12)) (CertSideR3.join (CertSideR3.join rSeg1_s13 rSeg1_s14) (CertSideR3.join rSeg1_s15 rSeg1_s16)))) (CertSideR3.join rSeg1_s17 rSeg1_s18))
r3SideLPart pt 3499 3519 384 2687 false 24 249 146 34 1 3134 250 1 3134 from 0 to 13 step 6 as lPart1
end Collatz.RiseCapsR3.Cap3499.T011
