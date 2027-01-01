import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 89 of 290 (174 runs). -/

namespace Collatz.Floor43.Part089

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 385, 65, 321, 193, 449, 289, 161, 417, 225, 481, 17, 273, 145, 401, 81, 337, 209,
  49, 305, 177, 433, 113, 369, 241, 497, 9, 265, 73, 201, 457, 41, 297, 169, 425, 105, 361, 233,
  489, 25, 281, 153, 89, 345, 249, 505, 5, 133, 389, 197, 453, 37, 293, 165, 421, 101, 357, 229,
  485, 21, 277, 85, 213, 469, 199, 455, 39, 295, 359, 231, 487, 175, 431, 111, 367, 495, 31, 287,
  415, 63, 319, 127, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  599, 0, 605, 809, 806, 0, 0, 417, 401, 624, 0, 634, 421, 413, 0, 0, 255, 255, 602, 0, 621, 435,
  408, 0, 420, 0, 424, 421, 402, 0, 0, 603, 632, 0, 410, 422, 263, 0, 250, 615, 610, 0, 0, 425,
  412, 617, 0, 601, 795, 836, 0, 0, 407, 435, 625, 0, 628, 422, 413, 0, 767, 0, 787, 599, 609, 0,
  0, 983, 984, 781, 0, 850, 602, 609, 0, 0, 406, 410, 615, 0, 635, 796, 782, 0, 0, 418, 412, 250,
  0, 253, 418, 0, 409, 0, 624, 611, 420, 0, 410, 771, 836, 0, 0, 635, 619, 605, 0, 618, 426, 442,
  0, 0, 241, 243, 420, 0, 429, 435, 413, 0, 0, 619, 612, 438, 0, 407, 623, 601, 0, 0, 416, 436,
  419, 410, 0, 0, 262, 258, 0, 415, 438, 257, 0, 256, 424, 410, 0, 622, 0, 616, 410, 414, 0, 252,
  250, 0, 0, 449, 423, 240, 0, 252, 419, 418, 0, 0, 442, 443, 616, 0, 610, 647, 603, 0, 0, 433,
  411, 603, 0, 602, 810, 775, 0, 0, 415, 414, 262, 0, 253, 432, 0, 411, 0, 609, 638, 420, 0, 412,
  245, 0, 251, 416, 451, 0, 0, 242, 243, 417, 0, 412, 440, 412, 0, 0, 427, 423, 622, 0, 606, 240,
  0, 252, 421, 428, 0, 0, 626, 595, 406, 0, 428, 0, 410, 440, 626, 0, 605, 418, 410, 0, 419, 0,
  418, 0, 425, 409, 642, 0, 599, 612, 0, 663, 813, 826, 0, 0, 425, 420, 624, 0, 634]

theorem paths_eq : openPaths subDepth (top 89) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 89) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 4 7 9 11 13 18 20 22 26 28 32 35 39 40 44 47 48 49 52 54 56 58 60
  62 63 64 67 68 69 71 72 73 77 80 81 82 85 89 94 95 98 99 100 103 104 105
  107 109 114 117 121 122 125 127 131 133 139 143 147 149 151 157 161 166 168
  170 171 172 176 179 180 181 184 188 193 194 197 201 206 210 214 216 218 222
  226 227 230 233 236 238 242 245 248 249 251 252 253 256 258 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 89) :=
  covered_of_runs_from hV (top_valid 89) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part089
