import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 54 of 290 (174 runs). -/

namespace Collatz.Floor43.Part054

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 72, 200, 456, 40, 296, 168, 424, 104, 360, 232, 488, 24, 280, 152, 88, 344, 4, 260, 132,
  388, 68, 324, 196, 452, 36, 292, 356, 228, 484, 276, 148, 404, 84, 340, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 12, 268, 140, 76, 332, 44, 300, 172, 428, 108, 364, 236, 492, 156, 412,
  92, 348, 220, 60, 316, 130, 386, 66, 322, 194, 450, 98, 354, 482, 50, 178, 434, 242, 498, 10,
  266, 42, 298, 426, 106, 362]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 422, 440, 250, 0, 264, 410, 0, 409, 0, 623, 620, 414, 0, 451, 790, 782, 0, 0, 614, 615, 594,
  0, 615, 414, 420, 0, 0, 261, 252, 433, 0, 411, 434, 416, 0, 0, 622, 633, 419, 0, 445, 645, 642,
  0, 0, 403, 412, 422, 417, 0, 0, 259, 250, 411, 422, 0, 0, 638, 599, 433, 0, 425, 237, 248, 0, 0,
  611, 612, 788, 0, 797, 424, 408, 0, 0, 611, 618, 265, 0, 256, 444, 409, 0, 0, 426, 423, 446, 0,
  422, 623, 623, 0, 420, 0, 408, 409, 427, 0, 0, 622, 611, 611, 0, 624, 410, 425, 0, 0, 633, 622,
  789, 0, 787, 803, 785, 0, 0, 633, 607, 630, 0, 621, 404, 410, 0, 0, 809, 779, 613, 0, 615, 981,
  970, 0, 0, 823, 806, 425, 0, 454, 634, 635, 0, 0, 415, 413, 428, 437, 0, 0, 265, 246, 0, 619,
  620, 432, 0, 437, 244, 255, 0, 0, 417, 435, 808, 0, 787, 633, 596, 0, 0, 612, 638, 420, 0, 436,
  418, 0, 411, 250, 252, 0, 0, 403, 429, 624, 0, 614, 433, 450, 0, 244, 0, 248, 411, 422, 0, 417,
  429, 0, 0, 617, 622, 633, 0, 625, 438, 433, 0, 0, 611, 607, 775, 0, 790, 0, 611, 628, 411, 0,
  414, 0, 411, 458, 0, 415, 413, 649, 606, 0, 0, 410, 425, 0, 248, 247, 429, 0, 407, 419, 409, 0,
  0, 249, 245, 605, 0, 596, 423, 421, 0, 410, 0, 424, 274, 241, 0, 0, 449, 417]

theorem paths_eq : openPaths subDepth (top 54) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 54) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 15 16 19 20 21 23 25 30 33 37 38 41 43 47 49 54 58 59 62 67
  68 69 71 72 76 77 81 85 87 90 91 95 97 101 102 104 106 110 111 113 114 115
  118 119 120 122 124 127 128 129 131 132 133 136 137 138 141 142 146 148 154
  155 158 163 165 167 168 169 172 173 176 179 184 186 188 190 195 198 202 203
  204 206 208 212 213 215 217 218 221 224 227 229 233 237 240 245 248 250 254
  259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 54) :=
  covered_of_runs_from hV (top_valid 54) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part054
