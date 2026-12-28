import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap22633.T040R04

namespace Collatz.RiseCapsR3.Cap22633.T041
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

noncomputable def pt : R3Table :=
  r3Table% 22633 22660 10752 15871 0 64 5598 3275 34 1 11900 5595 5 21 19 "3cb5fbc1f06c1014f;152629b9708e70111;3c08a94d809eb0177;233eca650b4900af;3dddfa7160c2a0065;1aee785a70cd900be;12273acbc0d6a00cb;12967b1fc0ffe0097;2ba10c6f110120172;4ac8925612bf016a;125617a5b12d30119;2b98f8171134b010f;3e3717d9313fa0176;1d91119ac16ed0040;3c3571d6417dd004d;3140f6eb31b750102;112fa107c1e27013e;2049ae2941fbc0043;32342699d2084008d;38cb66f6421240055;5d291af1225f00e3;21c97f20622a500e3;9cf9c87233100b9;a2f8dec923ea0047;2df6598e0259d017c;9cd908e927be0168;1b841609e29080168;c3be94de29ee00c9;2c4585e742bbf0096;10df4df642de5013d;15924e8b82e0d00c1"

-- One command per residue of A: a block of 5 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 5 times the memory.

r3SideLPart pt 22633 22660 10752 15871 false 64 5598 3275 34 1 11900 5595 1 11900 from 0 to 3 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 10752 15871 false 64 5598 3275 34 2 11900 5595 1 11900 from 0 to 3 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 10752 15871 false 64 5598 3275 34 3 11900 5595 1 11900 from 0 to 3 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 10752 15871 false 64 5598 3275 34 4 11900 5595 1 11900 from 0 to 3 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 10752 15871 false 64 5598 3275 34 5 11900 5595 1 11900 from 0 to 3 step 1 as lPart1_r4

end Collatz.RiseCapsR3.Cap22633.T041
