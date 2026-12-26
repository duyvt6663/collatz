import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap8903.Cutoffs04

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap8903.T010
noncomputable def pt : R3Table :=
  r3Table% 8903 8929 896 2687 0 1 561 329 34 1 8026 562 1 20 18 "288c9d59c003f000d;94b4f1b001150008;24007b517011e0007;3f4a07cd401f00007;32004100302930017;103f9ed5602d80010;3f28d277030e0004;26d800d2b03910002;30c72232403b70005;26d90b5db03c60001;2ebaa2266047a0009;1608636d60485000b;246b85e1704c8000f;63f7641a04d40016;2e6f32f040509000f;e73bce9c05550005;1657a7e1905d10013;1bbcffe4906b5000f;1a8367fe306da0013;3342a26570750000e;1e1bac6d407720009;29b9d128807b10009;23f948e0c08230014;139a4422e0a9a000b;1af8581220ab30008;1850983160b170002;1bdaf27bc0b490016;3b7e2bbf30cf6000b;2fdd6ec550dd1000b;2e0b569400e72000c;9364551f0f820010;13a175843107a0017;3bc60a19c12560015;27b1450eb14240006;2403ea0f314300001;32f15613b14f20006;5c15c18e15d00006;2ed183cda15f9000f;1ecaa3f49171b0006;1a934c5f4172e000a;1d1d0450f185e0004;e14679c01af70009;16f37be631b5f0004;3e3e4f94e1c400012;384dedce51c410009;3cf7367621d070009;322ace971d720016;2f62c5cc41d830009;39ce758fa1d8b0014;3f64482021e780001;21c36d0861ea2000b;19282fd871ec1000e;2e20c8f671f0e0014"
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 0 to 1051 step 128 as rSeg1_s1
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 1051 to 2095 step 128 as rSeg1_s2
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 2095 to 3139 step 128 as rSeg1_s3
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 3139 to 4183 step 128 as rSeg1_s4
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 4183 to 5227 step 128 as rSeg1_s5
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 5227 to 6271 step 128 as rSeg1_s6
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 6271 to 7315 step 128 as rSeg1_s7
r3SideRPart pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 from 7315 to 8005 step 128 as rSeg1_s8
theorem rSeg1 : CertSideR3 pt 8903 8929 896 1 23 false 561 329 34 22 8026 1 0 8005 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8)))
r3SideLPart pt 8903 8929 896 2687 false 1 561 329 34 1 8026 562 1 8026 from 0 to 13 step 5 as lPart1_s1
r3SideLPart pt 8903 8929 896 2687 false 1 561 329 34 1 8026 562 1 8026 from 13 to 15 step 5 as lPart1_s2
theorem lPart1 : CertSideL3 pt 8903 8929 896 2687 false 1 561 329 34 1 8026 562 1 8026 0 15 :=
  (CertSideL3.join lPart1_s1 lPart1_s2)
end Collatz.RiseCapsR3.Cap8903.T010

namespace Collatz.RiseCapsR3.Cap8903.T011
noncomputable def pt : R3Table :=
  r3Table% 8903 8929 2688 6911 0 1 1692 990 34 1 6234 1693 1 19 17 "26886140800ca000c;1bc3a1fdd025c0003;2b5bbeb2408ed0005;2c91066ea0bbc0011;296ef49430f2b0015;a45bce66121b000a"
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 0 to 1051 step 128 as rSeg1_s1
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 1051 to 2095 step 128 as rSeg1_s2
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 2095 to 3139 step 128 as rSeg1_s3
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 3139 to 4183 step 128 as rSeg1_s4
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 4183 to 5227 step 128 as rSeg1_s5
r3SideRPart pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 from 5227 to 6214 step 128 as rSeg1_s6
theorem rSeg1 : CertSideR3 pt 8903 8929 2688 1 23 false 1692 990 34 21 6234 1 0 6214 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join rSeg1_s5 rSeg1_s6))
r3SideLPart pt 8903 8929 2688 6911 false 1 1692 990 34 1 6234 1693 1 6234 from 0 to 4 step 2 as lPart1
end Collatz.RiseCapsR3.Cap8903.T011
