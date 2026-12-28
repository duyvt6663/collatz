import Collatz.RiseCapsR3.Cap8903.T027Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap8903.Batch010
import Collatz.RiseCapsR3.Cap8903.T027R05
import Collatz.RiseCapsR3.Cap8903.T027R06
import Collatz.RiseCapsR3.Cap8903.T028R03

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap8903.T027
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 9 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 9 times the memory.
r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 1 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r0

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 2 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r1

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 3 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r2

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 4 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r3

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 5 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r4

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 6 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r5

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 7 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r6

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 8 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r7

r3SideLPart pt 8903 8929 896 3839 false 896 1123 657 34 9 8026 1116 1 8026 from 0 to 8 step 1 as lPart1_r8

end Collatz.RiseCapsR3.Cap8903.T027
