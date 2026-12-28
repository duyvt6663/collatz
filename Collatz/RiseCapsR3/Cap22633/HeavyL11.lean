import Collatz.RiseCapsR3.Cap22633.T062Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL09

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T062
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 9 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 9 times the memory.
r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 1 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 2 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 3 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 4 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 5 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r4

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 6 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r5

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 7 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r6

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 8 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r7

r3SideLPart pt 22633 22660 3840 6911 false 1792 3544 2074 34 9 18812 3537 1 18812 from 0 to 6 step 1 as lPart1_r8

end Collatz.RiseCapsR3.Cap22633.T062
