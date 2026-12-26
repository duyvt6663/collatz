import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap22633.T051R04

namespace Collatz.RiseCapsR3.Cap22633.T052
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

noncomputable def pt : R3Table :=
  r3Table% 22633 22660 6912 15871 0 384 4598 2690 34 1 4338 4595 5 20 19 ""

-- One command per residue of A: a block of 5 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 5 times the memory.

r3SideLPart pt 22633 22660 6912 15871 false 384 4598 2690 34 1 4338 4595 1 4338 from 0 to 1 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 6912 15871 false 384 4598 2690 34 2 4338 4595 1 4338 from 0 to 1 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 6912 15871 false 384 4598 2690 34 3 4338 4595 1 4338 from 0 to 1 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 6912 15871 false 384 4598 2690 34 4 4338 4595 1 4338 from 0 to 1 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 6912 15871 false 384 4598 2690 34 5 4338 4595 1 4338 from 0 to 1 step 1 as lPart1_r4

end Collatz.RiseCapsR3.Cap22633.T052
