import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 236 of 290 (174 runs). -/

namespace Collatz.Floor43.Part236

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  65, 321, 161, 417, 97, 353, 481, 41, 297, 105, 233, 489, 25, 153, 409, 185, 441, 121, 377, 249,
  505, 131, 387, 67, 323, 195, 35, 291, 163, 419, 99, 355, 227, 483, 275, 147, 403, 211, 467, 115,
  371, 11, 267, 139, 395, 331, 203, 459, 43, 299, 171, 427, 107, 363, 235, 491, 27, 283, 411, 91,
  347, 59, 315, 187, 443, 123, 379, 251, 507, 143, 399, 79, 335, 207, 31, 287, 159, 415, 95, 351,
  223, 479, 63, 319, 127, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 433, 404, 251, 0, 241, 0, 266, 258, 425, 0, 401, 643, 625, 0, 0, 412, 434, 415, 424, 0, 0,
  412, 423, 258, 0, 261, 408, 0, 407, 0, 626, 608, 411, 0, 432, 413, 416, 0, 650, 0, 610, 413, 423,
  0, 0, 426, 405, 596, 0, 655, 602, 636, 0, 0, 426, 439, 618, 0, 611, 813, 779, 0, 0, 421, 405,
  261, 0, 244, 428, 424, 0, 0, 645, 627, 427, 0, 420, 0, 418, 408, 619, 0, 634, 791, 794, 0, 0,
  629, 621, 656, 0, 621, 405, 428, 0, 0, 257, 259, 408, 0, 420, 0, 418, 441, 418, 0, 438, 628, 602,
  0, 448, 416, 0, 0, 239, 246, 268, 260, 0, 0, 411, 416, 0, 799, 775, 610, 0, 605, 634, 611, 0, 0,
  422, 403, 426, 408, 0, 0, 402, 416, 650, 0, 603, 778, 770, 0, 0, 965, 1000, 802, 0, 800, 608,
  609, 0, 0, 794, 795, 614, 0, 606, 606, 628, 0, 0, 417, 421, 610, 0, 630, 413, 409, 0, 464, 0,
  430, 242, 246, 0, 0, 434, 421, 0, 423, 430, 638, 0, 617, 435, 417, 0, 0, 260, 260, 607, 0, 608,
  783, 845, 0, 0, 437, 402, 609, 0, 625, 0, 419, 425, 242, 0, 250, 434, 442, 0, 0, 611, 621, 418,
  0, 420, 623, 627, 0, 0, 410, 426, 260, 0, 238, 421, 418, 0, 0, 775, 793, 610, 0, 625, 606, 640,
  0, 0, 419, 413, 420, 0, 425, 252, 240, 0, 430, 425, 0, 652, 0, 647, 419, 423, 0]

theorem paths_eq : openPaths subDepth (top 236) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 236) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 12 13 17 19 23 27 31 32 35 37 41 43 47 50 51 52 56 59 60 61 64 68 73
  74 77 80 83 84 85 88 89 90 92 94 99 103 105 108 109 112 117 122 124 125 126
  128 129 130 134 136 140 143 144 145 148 149 150 152 153 154 157 158 159 161
  162 163 167 170 172 176 181 184 186 188 190 195 197 198 199 202 204 206 209
  213 217 218 221 223 227 231 235 236 237 239 240 241 245 248 252 255 257 259
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 236) :=
  covered_of_runs_from hV (top_valid 236) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part236
