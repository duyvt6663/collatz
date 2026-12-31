import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 15 of 290 (174 runs). -/

namespace Collatz.Floor43.Part015

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 384, 64, 320, 16, 272, 144, 400, 80, 336, 208, 464, 304, 176, 432, 240, 496, 132, 388,
  68, 324, 452, 36, 292, 20, 276, 148, 404, 84, 340, 212, 468, 52, 308, 372, 244, 500, 12, 268, 76,
  204, 460, 44, 300, 172, 428, 108, 364, 236, 492, 28, 284, 156, 412, 92, 348, 220, 476, 60, 316,
  188, 444, 124, 380, 508, 18, 274, 146, 82, 338, 242, 498, 74, 330, 202, 42, 298, 170, 426, 106,
  362, 282, 154, 410, 218, 474]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  643, 0, 632, 419, 436, 0, 417, 0, 435, 250, 242, 0, 0, 420, 429, 617, 597, 0, 0, 787, 790, 422,
  0, 424, 618, 631, 0, 0, 404, 431, 259, 0, 247, 628, 626, 0, 0, 415, 403, 418, 415, 0, 0, 419,
  436, 646, 0, 618, 419, 0, 442, 251, 247, 0, 262, 0, 256, 406, 418, 0, 0, 639, 613, 411, 0, 416,
  0, 441, 410, 427, 0, 438, 252, 247, 0, 0, 432, 420, 622, 0, 641, 416, 407, 0, 0, 254, 252, 620,
  0, 607, 775, 814, 0, 0, 402, 418, 633, 0, 618, 256, 251, 0, 0, 421, 408, 411, 0, 425, 434, 444,
  0, 0, 602, 653, 440, 0, 418, 239, 239, 0, 413, 430, 0, 622, 0, 607, 407, 420, 0, 0, 804, 785,
  626, 0, 616, 610, 630, 0, 0, 430, 426, 236, 0, 242, 418, 414, 0, 0, 410, 402, 622, 0, 618, 627,
  613, 0, 0, 835, 796, 437, 0, 434, 618, 621, 0, 0, 605, 630, 776, 0, 793, 786, 839, 0, 0, 967,
  971, 421, 0, 409, 633, 618, 0, 0, 786, 788, 636, 0, 605, 607, 631, 0, 0, 404, 418, 431, 431, 0,
  419, 0, 416, 611, 616, 0, 0, 440, 421, 415, 438, 0, 0, 245, 252, 0, 433, 441, 261, 0, 245, 0,
  415, 423, 648, 0, 658, 425, 415, 0, 417, 0, 428, 619, 621, 0, 0, 790, 795, 607, 0, 642, 647, 621,
  0, 0, 424, 431, 407, 0, 413, 424, 417, 0, 0, 611, 614, 0, 428, 437, 245, 0, 256]

theorem paths_eq : openPaths subDepth (top 15) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 15) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 8 13 15 16 19 20 21 24 25 29 33 34 38 40 44 47 50 54 58 62 65 68 71
  76 78 80 82 87 89 90 91 94 96 98 103 105 108 112 113 116 120 123 125 127
  130 131 132 134 135 136 140 144 148 150 152 153 154 157 158 159 162 163 166
  167 168 170 171 172 175 176 177 180 181 184 185 186 188 189 190 194 196 200
  202 206 208 214 218 222 224 226 230 232 235 236 237 239 240 241 245 248 250
  254 257 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 15) :=
  covered_of_runs_from hV (top_valid 15) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part015
