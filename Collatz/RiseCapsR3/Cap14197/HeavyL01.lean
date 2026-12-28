import Collatz.RiseCapsR3.Cap14197.T034Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap14197.T035Run
import Collatz.RiseCapsR3.Cap14197.T036R01
import Collatz.RiseCapsR3.Cap14197.T036R02
import Collatz.RiseCapsR3.Cap14197.T036R03
import Collatz.RiseCapsR3.Cap14197.T036R04

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

-- One command per residue of A: a block of 9 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 9 times the memory.
r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 1 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r0

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 2 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r1

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 3 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r2

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 4 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r3

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 5 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r4

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 6 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r5

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 7 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r6

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 8 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r7

r3SideLPart pt 14197 14227 1792 5247 false 1792 2257 1321 34 9 12424 2250 1 12424 from 0 to 6 step 1 as lPart1_r8

end Collatz.RiseCapsR3.Cap14197.T034
