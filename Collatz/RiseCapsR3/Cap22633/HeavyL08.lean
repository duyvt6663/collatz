import Collatz.RiseCapsR3.Cap22633.T040Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL06

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T040
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 3 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 3 times the memory.
r3SideLPart pt 22633 22660 5248 10751 false 64 3346 1958 34 1 17404 3345 1 17404 from 0 to 6 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 5248 10751 false 64 3346 1958 34 2 17404 3345 1 17404 from 0 to 6 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 5248 10751 false 64 3346 1958 34 3 17404 3345 1 17404 from 0 to 6 step 1 as lPart1_r2

end Collatz.RiseCapsR3.Cap22633.T040
