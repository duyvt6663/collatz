import Collatz.RiseCapsR3.Cap22633.T067Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL04

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 6 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 6 times the memory.
r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 1 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 2 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 3 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 4 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 5 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r4

r3SideLPart pt 22633 22660 1 5247 false 3840 2416 1414 34 6 22633 2412 1 22651 from 0 to 10 step 1 as lPart1_r5

end Collatz.RiseCapsR3.Cap22633.T067
