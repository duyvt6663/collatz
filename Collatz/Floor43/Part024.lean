import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 24 of 290 (174 runs). -/

namespace Collatz.Floor43.Part024

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 160, 416, 96, 352, 480, 16, 272, 144, 400, 80, 336,
  208, 464, 48, 176, 432, 240, 496, 8, 264, 40, 296, 424, 104, 360, 24, 280, 344, 216, 472, 56,
  312, 184, 440, 120, 376, 248, 504, 36, 292, 356, 228, 484, 276, 148, 404, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 214, 470, 54, 310, 118, 246, 502, 14, 270, 142, 398, 78, 334, 46, 302,
  174, 190, 446, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  607, 626, 0, 0, 812, 773, 433, 0, 431, 612, 603, 0, 0, 614, 622, 780, 0, 809, 806, 820, 0, 0,
  973, 996, 407, 0, 414, 624, 608, 0, 0, 784, 779, 607, 0, 618, 640, 597, 0, 0, 416, 414, 404, 429,
  0, 0, 810, 794, 613, 0, 615, 630, 607, 0, 0, 418, 412, 249, 0, 235, 420, 416, 0, 0, 406, 416,
  633, 0, 630, 405, 430, 0, 629, 0, 631, 456, 425, 0, 248, 264, 0, 0, 417, 414, 415, 0, 411, 253,
  237, 0, 0, 615, 611, 457, 0, 424, 0, 429, 426, 253, 0, 246, 418, 408, 0, 261, 251, 0, 0, 410,
  419, 422, 0, 436, 415, 409, 0, 0, 643, 609, 610, 0, 605, 785, 792, 0, 0, 406, 405, 609, 0, 622,
  403, 419, 0, 0, 247, 239, 618, 0, 593, 414, 420, 0, 254, 235, 0, 0, 434, 421, 442, 0, 426, 418,
  418, 0, 0, 593, 647, 423, 396, 0, 0, 418, 423, 599, 0, 616, 420, 0, 410, 264, 261, 0, 0, 399,
  420, 240, 0, 248, 598, 624, 0, 0, 415, 423, 418, 0, 427, 615, 602, 0, 0, 771, 807, 626, 0, 610,
  0, 440, 408, 244, 0, 257, 400, 445, 0, 0, 245, 243, 0, 413, 442, 614, 603, 0, 0, 427, 419, 411,
  0, 411, 619, 622, 0, 0, 813, 844, 622, 0, 636, 613, 614, 0, 0, 425, 427, 0, 420, 423, 605, 0,
  631, 413, 419, 0, 0, 449, 415, 253, 0, 241, 412, 423, 0, 0, 629, 660, 421, 0, 413]

theorem paths_eq : openPaths subDepth (top 24) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 24) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 9 10 13 14 15 17 18 19 22 23 24 27 28 31 32 33 35 36 37 41 43
  46 47 48 50 51 52 56 60 64 66 68 70 74 76 82 84 88 92 95 98 102 106 111
  114 118 119 120 122 123 124 127 129 131 133 138 140 142 148 150 153 157 158
  160 164 167 170 175 179 181 185 188 190 193 194 195 197 200 204 209 213 214
  218 221 223 226 227 228 230 231 232 236 239 242 244 248 252 256 257 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 24) :=
  covered_of_runs_from hV (top_valid 24) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part024
