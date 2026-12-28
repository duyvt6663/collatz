import Collatz.RiseCapsR3.Cap22633.T069Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL05

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 16 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 16 times the memory.
r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 1 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r0

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 2 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r1

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 3 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r2

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 4 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r3

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 5 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r4

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 6 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r5

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 7 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r6

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 8 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r7

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 9 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r8

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 10 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r9

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 11 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r10

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 12 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r11

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 13 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r12

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 14 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r13

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 15 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r14

r3SideLPart pt 22633 22660 5248 8703 false 3840 5726 3350 34 16 17404 5712 1 17404 from 0 to 4 step 1 as lPart1_r15

end Collatz.RiseCapsR3.Cap22633.T069
