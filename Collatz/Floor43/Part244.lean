import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 244 of 290 (174 runs). -/

namespace Collatz.Floor43.Part244

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 65, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 273, 145, 401, 81, 337, 209, 465,
  49, 305, 177, 433, 113, 369, 497, 9, 265, 137, 393, 73, 329, 201, 457, 41, 297, 361, 233, 489,
  25, 281, 57, 313, 441, 121, 377, 5, 261, 133, 389, 69, 325, 197, 453, 293, 165, 421, 229, 485,
  53, 309, 373, 245, 501, 7, 263, 135, 71, 327, 231, 487, 271, 143, 399, 207, 463, 31, 287, 159,
  415, 95, 351, 63, 319, 191]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 410, 449, 238, 0, 261, 417, 0, 428, 0, 617, 623, 425, 0, 423, 788, 799, 0, 0, 621, 603, 635,
  0, 615, 416, 408, 0, 0, 251, 232, 415, 0, 418, 431, 438, 0, 0, 633, 644, 617, 0, 620, 800, 794,
  0, 0, 433, 456, 617, 0, 632, 624, 621, 0, 0, 802, 778, 789, 0, 791, 968, 971, 0, 0, 427, 417,
  604, 0, 618, 771, 781, 0, 0, 612, 633, 607, 0, 620, 420, 422, 0, 429, 0, 421, 412, 442, 0, 0,
  629, 605, 427, 0, 426, 276, 260, 0, 0, 631, 608, 809, 0, 791, 422, 406, 0, 0, 601, 601, 242, 0,
  237, 441, 441, 0, 0, 417, 418, 431, 0, 409, 634, 618, 0, 0, 420, 408, 254, 0, 237, 630, 613, 0,
  0, 413, 414, 428, 426, 0, 0, 263, 245, 414, 0, 421, 622, 0, 606, 786, 812, 0, 0, 418, 419, 620,
  0, 613, 418, 421, 0, 0, 242, 259, 615, 0, 613, 448, 412, 0, 420, 0, 417, 458, 414, 0, 0, 616,
  632, 0, 438, 423, 241, 0, 249, 244, 0, 246, 413, 416, 0, 0, 411, 402, 417, 0, 431, 608, 594, 0,
  0, 420, 406, 622, 0, 620, 442, 424, 0, 400, 0, 415, 243, 234, 0, 452, 420, 0, 0, 247, 243, 0,
  414, 428, 417, 0, 420, 617, 647, 0, 420, 431, 0, 0, 243, 249, 0, 418, 426, 635, 0, 663, 784, 781,
  0, 0, 629, 626, 609, 0, 632, 412, 435, 0, 416, 397, 0, 0, 608, 616, 438, 0, 430]

theorem paths_eq : openPaths subDepth (top 244) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 244) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 15 16 19 20 21 23 25 30 33 37 38 39 41 42 43 46 48 50 51 52
  55 56 57 59 60 61 64 66 68 69 70 73 74 75 77 79 83 85 89 92 97 98 99 101
  102 106 107 111 115 117 120 121 125 129 130 134 136 141 144 146 147 148 151
  153 155 157 162 164 166 170 172 176 179 185 190 192 195 196 200 203 205 209
  213 218 222 225 226 229 235 237 239 240 241 244 245 246 248 250 253 257 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 244) :=
  covered_of_runs_from hV (top_valid 244) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part244
