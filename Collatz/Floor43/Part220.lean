import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 220 of 290 (174 runs). -/

namespace Collatz.Floor43.Part220

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 33, 289, 97, 353, 225, 481, 145, 401, 81, 337, 209, 9, 265, 73, 201, 457, 169, 425,
  3, 131, 387, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147, 403, 83, 339, 211,
  467, 51, 307, 435, 115, 371, 243, 499, 11, 267, 139, 395, 75, 331, 203, 459, 299, 171, 427, 235,
  491, 219, 475, 59, 315, 379, 251, 507, 7, 263, 135, 391, 71, 327, 199, 455, 167, 423, 103, 359,
  231, 311, 183, 439, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  421, 411, 0, 0, 616, 604, 413, 0, 415, 614, 0, 610, 411, 420, 0, 776, 784, 0, 0, 612, 649, 621,
  0, 636, 405, 407, 0, 425, 431, 0, 0, 249, 239, 409, 0, 416, 620, 634, 0, 0, 417, 411, 410, 0,
  417, 270, 253, 0, 408, 422, 0, 619, 0, 632, 409, 404, 0, 438, 430, 0, 0, 253, 245, 417, 0, 432,
  0, 627, 656, 409, 0, 420, 254, 0, 244, 410, 427, 0, 0, 246, 237, 420, 0, 429, 408, 424, 0, 0,
  608, 614, 620, 0, 600, 417, 418, 0, 0, 632, 600, 800, 0, 771, 612, 614, 0, 0, 778, 805, 785, 0,
  795, 973, 981, 0, 0, 421, 413, 618, 0, 607, 784, 778, 0, 0, 618, 626, 636, 0, 615, 424, 409, 0,
  415, 0, 416, 806, 778, 0, 0, 653, 612, 608, 0, 604, 404, 419, 0, 0, 621, 605, 814, 0, 791, 432,
  426, 0, 0, 605, 605, 414, 0, 452, 241, 270, 0, 0, 620, 619, 427, 0, 408, 0, 433, 408, 433, 0,
  409, 646, 619, 0, 421, 438, 0, 0, 244, 243, 272, 0, 252, 424, 421, 0, 0, 245, 245, 421, 0, 406,
  436, 413, 0, 0, 422, 415, 649, 0, 610, 412, 406, 0, 0, 268, 246, 631, 0, 636, 411, 401, 0, 0,
  434, 412, 616, 0, 620, 787, 812, 0, 0, 617, 614, 0, 434, 429, 246, 0, 251, 409, 425, 0, 0, 605,
  642, 433, 0, 465, 0, 432, 409, 420, 0, 452, 619, 618, 0, 432, 407, 0, 0, 251, 252]

theorem paths_eq : openPaths subDepth (top 220) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 220) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 11 13 15 16 19 20 21 23 25 28 33 36 37 41 44 48 51 53 55 58 63 67
  68 71 75 80 84 88 89 90 92 94 98 99 101 102 103 106 107 108 110 111 112 115
  117 119 120 121 124 125 126 128 130 134 135 136 139 140 141 143 145 149 150
  152 153 157 158 161 166 167 170 173 176 178 181 186 190 195 198 202 204 206
  208 213 215 217 221 224 225 226 229 230 233 237 241 242 245 248 251 253 256
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 220) :=
  covered_of_runs_from hV (top_valid 220) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part220
