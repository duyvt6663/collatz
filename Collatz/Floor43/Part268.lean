import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 268 of 290 (174 runs). -/

namespace Collatz.Floor43.Part268

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  17, 273, 49, 305, 177, 113, 369, 137, 393, 73, 329, 201, 457, 105, 361, 233, 313, 185, 441, 249,
  505, 67, 323, 163, 419, 99, 355, 483, 19, 275, 403, 83, 339, 51, 307, 179, 435, 115, 371, 243,
  499, 11, 267, 139, 395, 75, 331, 203, 459, 43, 299, 107, 235, 491, 27, 155, 411, 91, 347, 219,
  475, 59, 315, 187, 443, 123, 379, 251, 507, 15, 271, 335, 207, 463, 47, 303, 175, 431, 111, 367,
  239, 495, 31, 287, 415, 95, 351]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 236, 243, 408, 0, 425, 408, 412, 0, 0, 614, 627, 415, 0, 423, 0, 428, 405, 240, 0, 231, 0,
  608, 605, 410, 0, 427, 416, 426, 0, 0, 608, 623, 807, 0, 803, 612, 617, 0, 408, 0, 414, 620, 608,
  0, 0, 428, 450, 416, 429, 0, 0, 410, 428, 609, 0, 619, 428, 0, 408, 240, 252, 0, 426, 410, 0, 0,
  255, 236, 248, 247, 0, 0, 406, 414, 615, 0, 608, 411, 428, 0, 432, 0, 413, 615, 612, 0, 0, 418,
  407, 418, 409, 0, 0, 255, 235, 413, 0, 409, 415, 0, 409, 614, 628, 0, 0, 418, 417, 240, 0, 246,
  602, 628, 0, 0, 774, 796, 426, 0, 418, 607, 603, 0, 0, 634, 630, 419, 0, 454, 256, 242, 0, 0,
  417, 419, 830, 0, 797, 609, 623, 0, 0, 645, 609, 416, 0, 404, 437, 404, 0, 0, 242, 258, 0, 420,
  448, 603, 606, 0, 0, 426, 412, 418, 0, 416, 0, 606, 633, 422, 0, 445, 422, 435, 0, 0, 610, 621,
  789, 0, 786, 614, 604, 0, 0, 636, 630, 811, 0, 785, 425, 432, 0, 0, 617, 619, 626, 0, 613, 845,
  819, 0, 0, 831, 806, 972, 0, 991, 262, 0, 264, 422, 422, 0, 0, 418, 408, 427, 0, 414, 634, 636,
  0, 0, 603, 603, 793, 0, 797, 400, 418, 0, 0, 611, 617, 419, 0, 413, 235, 274, 0, 0, 647, 602,
  421, 0, 422, 624, 600, 0, 0, 423, 426, 419, 419, 0, 0, 257, 268, 420, 0, 424]

theorem paths_eq : openPaths subDepth (top 268) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 268) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 17 22 23 26 28 32 33 35 36 37 41 43 47 49 53 56 59 63 68 74 77
  79 83 85 89 91 96 99 102 103 107 111 112 115 116 117 120 121 124 125 128 133
  135 137 138 139 142 143 146 148 154 156 157 161 164 167 170 172 176 177 179
  180 181 184 185 186 188 189 193 194 195 197 198 199 202 203 204 206 207 211
  215 218 220 223 224 225 227 228 232 233 236 241 242 245 247 251 253 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 268) :=
  covered_of_runs_from hV (top_valid 268) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part268
