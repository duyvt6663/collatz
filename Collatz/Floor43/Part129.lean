import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 129 of 290 (174 runs). -/

namespace Collatz.Floor43.Part129

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 392, 72, 328, 40, 296, 168, 424, 104, 360, 232, 488, 152, 408, 88, 344, 472, 4, 260, 132,
  388, 68, 324, 196, 452, 36, 292, 164, 100, 356, 20, 276, 148, 404, 84, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 140, 396, 76, 332, 460, 44, 300, 172, 428, 108, 364, 236, 492, 28, 156,
  412, 220, 476, 124, 380, 2, 258, 130, 386, 194, 450, 290, 162, 418, 50, 306, 370, 242, 498, 74,
  330, 170, 426, 106, 362, 234]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  660, 0, 612, 413, 422, 0, 406, 0, 425, 236, 245, 0, 0, 475, 425, 0, 414, 408, 620, 0, 627, 409,
  424, 0, 0, 236, 262, 639, 0, 602, 816, 804, 0, 0, 432, 410, 640, 0, 612, 264, 0, 254, 419, 441,
  0, 0, 654, 624, 421, 0, 422, 0, 412, 452, 0, 408, 411, 612, 0, 608, 809, 813, 0, 0, 613, 603,
  617, 0, 609, 419, 410, 0, 0, 242, 267, 436, 0, 419, 418, 442, 0, 0, 644, 627, 409, 0, 430, 0,
  418, 418, 245, 0, 253, 624, 0, 599, 807, 782, 0, 0, 424, 469, 606, 0, 625, 417, 418, 0, 658, 0,
  598, 429, 426, 0, 0, 1043, 964, 788, 0, 799, 658, 603, 0, 0, 780, 785, 612, 0, 595, 783, 782, 0,
  0, 408, 424, 613, 0, 630, 243, 0, 244, 411, 421, 0, 0, 646, 624, 424, 0, 405, 0, 408, 417, 634,
  0, 598, 406, 423, 0, 0, 649, 644, 795, 0, 821, 432, 411, 0, 0, 612, 627, 416, 0, 419, 247, 245,
  0, 0, 420, 425, 598, 641, 0, 0, 439, 402, 0, 251, 261, 432, 0, 421, 0, 413, 422, 251, 0, 253,
  647, 0, 627, 819, 782, 0, 0, 435, 427, 652, 0, 602, 646, 0, 607, 407, 419, 0, 422, 0, 411, 425,
  405, 0, 0, 607, 636, 248, 0, 262, 418, 405, 0, 0, 454, 432, 428, 0, 450, 617, 615, 0, 238, 0,
  250, 423, 403, 0, 446, 0, 438, 246, 262, 0, 0, 421, 419, 622, 0, 605, 407, 427, 0]

theorem paths_eq : openPaths subDepth (top 129) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 129) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 8 13 16 18 20 22 27 29 30 31 34 36 38 42 46 47 50 53 56 59 60 61 64
  65 66 68 70 75 78 82 83 86 89 93 95 96 97 100 102 104 106 110 112 115 116
  117 119 120 121 124 125 126 128 129 130 133 135 137 141 145 146 149 152 155
  157 161 162 164 165 169 170 173 178 180 181 185 189 193 197 200 201 202 205
  207 209 210 212 214 218 220 224 228 232 234 237 238 243 246 250 255 257 259
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 129) :=
  covered_of_runs_from hV (top_valid 129) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part129
