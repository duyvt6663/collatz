import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap14197.T009R03

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap14197.T013
noncomputable def pt : R3Table :=
  r3Table% 14197 14227 3840 8703 0 1 2420 1416 34 1 10376 2420 2 20 19 "31c48a4a0008d003d;1fc8e0132010d0021;652cfea3020d0024;119ec2ba6029b0013;2bd4ec2fe0595002c;1155a260b06130032;63b40d40a5b0037;d3354ff40af30035;1d8001b980d130035;27bf99d680f85003c;3e126609f10150012;aee53d3c11bb002e;3f71680e419e30002;3f18fb3aa1c49002e;a4c1ba081cd10006;2c61b8d621d390034;29e4f1b431ff5000a;14f28cc88214f001a;311abf47625ab0029;2d422e1e625cd0004;39e8d379c26db0003;331e7cd5a28790004"
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 0 to 391 step 128 as rSeg1_s1
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 391 to 772 step 128 as rSeg1_s2
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 772 to 1153 step 128 as rSeg1_s3
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 1153 to 1534 step 128 as rSeg1_s4
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 1534 to 1915 step 128 as rSeg1_s5
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 1915 to 2296 step 128 as rSeg1_s6
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 2296 to 2677 step 128 as rSeg1_s7
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 2677 to 3058 step 128 as rSeg1_s8
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 3058 to 3439 step 128 as rSeg1_s9
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 3439 to 3820 step 128 as rSeg1_s10
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 3820 to 4201 step 128 as rSeg1_s11
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 4201 to 4582 step 128 as rSeg1_s12
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 4582 to 4963 step 128 as rSeg1_s13
r3SideRPart pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 from 4963 to 5177 step 128 as rSeg1_s14
theorem rSeg1 : CertSideR3 pt 14197 14227 3840 1 63 false 2420 1416 34 23 10376 2 0 5177 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s9 rSeg1_s10) (CertSideR3.join rSeg1_s11 rSeg1_s12)) (CertSideR3.join rSeg1_s13 rSeg1_s14)))
r3SideLPart pt 14197 14227 3840 8703 false 1 2420 1416 34 1 10376 2420 2 10376 from 0 to 2 step 1 as lPart1_s1
r3SideLPart pt 14197 14227 3840 8703 false 1 2420 1416 34 1 10376 2420 2 10376 from 2 to 4 step 1 as lPart1_s2
r3SideLPart pt 14197 14227 3840 8703 false 1 2420 1416 34 1 10376 2420 2 10376 from 4 to 5 step 1 as lPart1_s3
theorem lPart1 : CertSideL3 pt 14197 14227 3840 8703 false 1 2420 1416 34 1 10376 2420 2 10376 0 5 :=
  (CertSideL3.join (CertSideL3.join lPart1_s1 lPart1_s2) lPart1_s3)
end Collatz.RiseCapsR3.Cap14197.T013

namespace Collatz.RiseCapsR3.Cap14197.T014
noncomputable def pt : R3Table :=
  r3Table% 14197 14227 8704 10751 0 1 5490 3212 34 1 5512 5491 1 18 16 ""
r3SideRPart pt 14197 14227 8704 1 63 false 5490 3212 34 22 5512 1 from 0 to 5491 step 128 as rSeg1
r3SideLPart pt 14197 14227 8704 10751 false 1 5490 3212 34 1 5512 5491 1 5512 from 0 to 2 step 8 as lPart1
end Collatz.RiseCapsR3.Cap14197.T014
