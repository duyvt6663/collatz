import Collatz.RiseCapsR3.Cap22633.T054Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL01

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T054
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 5 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 5 times the memory.
r3SideLPart pt 22633 22660 6912 14473 false 384 4598 2690 34 1 11938 4595 1 11938 from 0 to 3 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 6912 14473 false 384 4598 2690 34 2 11938 4595 1 11938 from 0 to 3 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 6912 14473 false 384 4598 2690 34 3 11938 4595 1 11938 from 0 to 3 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 6912 14473 false 384 4598 2690 34 4 11938 4595 1 11938 from 0 to 3 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 6912 14473 false 384 4598 2690 34 5 11938 4595 1 11938 from 0 to 3 step 1 as lPart1_r4

end Collatz.RiseCapsR3.Cap22633.T054
