import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 71 of 290 (174 runs). -/

namespace Collatz.Floor43.Part071

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  37, 293, 101, 229, 485, 21, 149, 405, 181, 437, 117, 373, 245, 501, 157, 413, 93, 349, 477, 61,
  317, 139, 395, 75, 331, 203, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 123, 251, 507, 7,
  263, 135, 391, 327, 199, 455, 39, 295, 167, 423, 103, 359, 231, 487, 23, 279, 407, 87, 343, 55,
  311, 183, 439, 119, 375, 247, 503, 271, 143, 399, 207, 463, 111, 367, 31, 287, 159, 415, 95, 351,
  223, 479, 63, 319, 191, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  407, 0, 414, 262, 272, 0, 424, 433, 0, 615, 0, 634, 418, 434, 0, 0, 429, 422, 623, 609, 0, 0,
  413, 407, 428, 0, 430, 617, 636, 0, 0, 622, 618, 437, 0, 418, 634, 629, 0, 0, 785, 776, 245, 0,
  236, 412, 400, 0, 0, 615, 615, 434, 0, 423, 0, 408, 417, 453, 0, 421, 268, 274, 0, 431, 0, 417,
  241, 238, 0, 0, 409, 427, 617, 0, 603, 415, 417, 0, 0, 602, 602, 454, 0, 438, 248, 242, 0, 0,
  406, 416, 796, 0, 800, 633, 599, 0, 0, 620, 618, 426, 0, 403, 438, 415, 0, 0, 241, 258, 0, 433,
  435, 615, 611, 0, 0, 419, 429, 775, 0, 777, 628, 618, 0, 0, 620, 637, 420, 0, 417, 0, 441, 424,
  460, 0, 443, 611, 608, 0, 0, 778, 775, 967, 0, 962, 787, 790, 0, 0, 624, 636, 789, 0, 799, 619,
  632, 0, 0, 602, 621, 427, 0, 412, 609, 623, 0, 0, 413, 419, 422, 446, 0, 0, 247, 234, 411, 0,
  419, 410, 0, 417, 635, 632, 0, 0, 425, 417, 238, 0, 244, 617, 625, 0, 0, 785, 828, 423, 0, 418,
  608, 660, 0, 421, 0, 430, 415, 413, 0, 0, 630, 627, 0, 426, 408, 242, 0, 248, 0, 241, 242, 420,
  0, 435, 437, 0, 437, 628, 631, 0, 0, 786, 780, 631, 0, 615, 605, 653, 0, 0, 423, 413, 266, 0,
  247, 437, 428, 0, 0, 407, 415, 633, 0, 626, 430, 418, 0, 419, 0, 439, 256, 251, 0]

theorem paths_eq : openPaths subDepth (top 71) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 71) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 17 19 23 26 28 31 32 35 37 40 41 44 49 50 53 56 59 63 67 72 74
  76 80 83 88 90 92 93 94 97 98 101 103 109 111 112 116 117 119 120 121 124
  125 128 131 134 136 139 140 141 143 144 145 148 149 150 152 153 154 157 158
  161 163 167 169 174 177 180 181 185 189 190 193 194 195 198 199 203 205 209
  212 218 222 225 226 229 230 231 233 234 235 239 243 247 249 251 253 257 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 71) :=
  covered_of_runs_from hV (top_valid 71) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part071
