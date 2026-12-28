import Collatz.RiseCapsR3.Cap22633.T063Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL02

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 9 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 9 times the memory.
r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 1 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 2 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 3 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 4 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 5 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r4

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 6 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r5

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 7 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r6

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 8 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r7

r3SideLPart pt 22633 22660 6912 13055 false 1792 5479 3206 34 9 15740 5472 1 15740 from 0 to 3 step 1 as lPart1_r8

end Collatz.RiseCapsR3.Cap22633.T063
