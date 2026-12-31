import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 257 of 290 (174 runs). -/

namespace Collatz.Floor43.Part257

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 64, 320, 192, 32, 288, 16, 272, 144, 400, 80, 336, 208, 464, 48, 304, 112, 240, 496, 8,
  264, 328, 200, 456, 40, 296, 168, 424, 104, 360, 232, 488, 24, 280, 152, 408, 88, 344, 216, 472,
  56, 312, 184, 440, 120, 376, 248, 12, 268, 140, 396, 76, 332, 204, 460, 44, 172, 428, 236, 492,
  60, 316, 124, 252, 508, 70, 326, 454, 38, 294, 166, 422, 102, 358, 22, 150, 406, 214, 470, 14,
  270, 398, 78, 334, 238, 494]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  415, 0, 403, 240, 242, 0, 0, 425, 424, 639, 0, 634, 414, 450, 0, 249, 0, 244, 440, 426, 0, 0,
  618, 615, 437, 0, 423, 262, 237, 0, 0, 409, 402, 777, 0, 789, 644, 602, 0, 0, 646, 656, 432, 0,
  429, 402, 420, 0, 0, 247, 236, 0, 414, 408, 628, 622, 0, 0, 420, 441, 252, 0, 276, 426, 442, 0,
  0, 415, 426, 412, 0, 431, 613, 614, 0, 0, 607, 595, 805, 0, 786, 406, 421, 0, 0, 614, 602, 423,
  0, 419, 262, 256, 0, 0, 622, 602, 420, 0, 419, 796, 819, 0, 0, 609, 646, 642, 0, 623, 438, 430,
  0, 0, 792, 775, 639, 0, 601, 969, 966, 0, 0, 773, 807, 612, 0, 608, 430, 409, 0, 0, 632, 608,
  809, 0, 799, 441, 417, 0, 0, 634, 623, 419, 0, 420, 776, 834, 0, 0, 663, 611, 606, 0, 600, 435,
  422, 0, 0, 246, 274, 430, 0, 422, 414, 429, 0, 0, 624, 606, 439, 0, 416, 0, 592, 618, 419, 0,
  417, 250, 0, 246, 422, 422, 0, 451, 408, 0, 0, 260, 258, 0, 430, 414, 613, 619, 0, 0, 423, 413,
  0, 613, 632, 419, 0, 428, 0, 434, 431, 625, 0, 640, 434, 449, 0, 0, 608, 610, 772, 0, 849, 425,
  436, 0, 0, 620, 624, 0, 430, 427, 624, 608, 0, 0, 419, 469, 0, 256, 246, 437, 0, 411, 637, 0,
  617, 406, 416, 0, 406, 0, 432, 248, 242, 0, 0, 432, 408, 0, 231, 259, 415, 0, 418]

theorem paths_eq : openPaths subDepth (top 257) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 257) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 18 22 23 26 31 33 35 36 37 40 41 44 46 52 54 55 59 63 67 69 72
  73 76 77 78 80 81 85 86 89 94 95 98 99 100 103 104 105 107 109 112 113 114
  116 117 118 121 122 123 125 127 131 132 134 135 139 140 143 144 145 148 149
  150 152 154 159 162 166 167 170 173 176 180 183 188 192 193 197 200 203 206
  209 211 215 216 218 219 223 224 227 229 233 237 240 242 244 248 253 257 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 257) :=
  covered_of_runs_from hV (top_valid 257) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part257
