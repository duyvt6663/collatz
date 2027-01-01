import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 43 of 290 (174 runs). -/

namespace Collatz.Floor43.Part043

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 352, 224, 480, 48, 304, 432, 112, 368, 4, 260, 132,
  388, 68, 324, 196, 452, 36, 292, 420, 100, 356, 84, 340, 180, 436, 116, 372, 500, 12, 268, 140,
  396, 76, 332, 204, 460, 44, 172, 428, 108, 364, 236, 492, 28, 284, 156, 412, 92, 348, 220, 476,
  60, 316, 124, 252, 508, 130, 386, 66, 322, 194, 34, 290, 10, 266, 330, 202, 458, 154, 410, 90,
  346, 218, 474, 122, 378, 250]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 405, 402, 613, 0, 611, 410, 434, 0, 0, 282, 240, 611, 0, 611, 784, 790, 0, 0, 415, 399, 604,
  0, 600, 259, 257, 0, 0, 438, 448, 413, 0, 436, 408, 425, 0, 0, 599, 618, 0, 642, 616, 426, 0,
  433, 0, 451, 424, 259, 0, 240, 406, 425, 0, 620, 0, 624, 454, 409, 0, 0, 617, 621, 812, 0, 792,
  403, 435, 0, 0, 616, 659, 435, 0, 411, 234, 247, 0, 0, 637, 605, 433, 0, 425, 0, 421, 436, 245,
  0, 272, 413, 416, 0, 0, 414, 422, 238, 0, 271, 0, 263, 251, 417, 0, 424, 630, 651, 0, 0, 424,
  416, 409, 418, 0, 0, 996, 966, 807, 0, 790, 625, 609, 0, 0, 790, 774, 604, 0, 593, 799, 789, 0,
  0, 410, 434, 654, 0, 618, 411, 424, 0, 629, 0, 613, 438, 418, 0, 0, 416, 411, 622, 0, 609, 765,
  774, 0, 0, 632, 627, 620, 0, 625, 421, 432, 0, 0, 248, 250, 438, 0, 414, 807, 778, 0, 0, 626,
  617, 611, 0, 610, 422, 426, 0, 0, 410, 420, 242, 0, 266, 422, 0, 412, 0, 630, 620, 411, 0, 438,
  430, 0, 417, 236, 246, 0, 0, 414, 419, 640, 0, 634, 418, 394, 0, 256, 0, 239, 418, 424, 0, 245,
  0, 241, 407, 426, 0, 0, 426, 407, 417, 0, 419, 620, 607, 0, 616, 0, 610, 448, 412, 0, 0, 409,
  408, 612, 0, 605, 777, 805, 0, 0, 605, 615, 419, 427, 0, 0, 625, 605, 424, 0, 408]

theorem paths_eq : openPaths subDepth (top 43) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 43) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 12 14 15 16 19 21 23 28 30 33 37 38 40 41 44 47 51 54 56 58 62 63
  65 66 70 71 74 79 80 83 86 90 94 98 102 105 106 110 112 115 116 117 119 120
  121 124 125 126 128 129 130 133 135 137 139 143 145 149 152 153 154 157 158
  159 161 163 168 171 172 175 176 177 179 181 185 189 193 194 197 200 205 207
  209 211 216 221 226 228 231 232 234 236 238 242 245 246 247 250 251 253 257
  260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 43) :=
  covered_of_runs_from hV (top_valid 43) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part043
