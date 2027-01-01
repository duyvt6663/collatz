import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 48 of 290 (174 runs). -/

namespace Collatz.Floor43.Part048

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 385, 33, 289, 97, 353, 225, 481, 145, 401, 81, 337, 465, 9, 265, 329, 201, 457, 169, 425,
  259, 131, 387, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147, 403, 83, 339, 211,
  467, 51, 307, 179, 115, 371, 243, 499, 11, 267, 139, 395, 75, 331, 203, 459, 43, 171, 427, 235,
  491, 219, 475, 59, 315, 123, 251, 507, 7, 263, 135, 391, 71, 327, 199, 455, 167, 423, 103, 359,
  487, 55, 183, 439, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 607, 662, 434, 0, 411, 0, 435, 409, 425, 415, 0, 0, 601, 593, 0, 597, 667, 814, 0, 770, 421,
  421, 0, 0, 606, 623, 0, 240, 251, 417, 0, 428, 607, 636, 0, 0, 415, 425, 431, 432, 0, 243, 243,
  0, 0, 454, 432, 422, 0, 421, 431, 435, 0, 0, 614, 627, 0, 250, 259, 416, 0, 434, 0, 407, 422,
  411, 0, 425, 613, 616, 0, 428, 439, 0, 0, 248, 240, 450, 0, 393, 243, 269, 0, 0, 597, 628, 410,
  0, 411, 421, 418, 0, 0, 615, 639, 800, 0, 792, 610, 615, 0, 0, 781, 786, 649, 0, 615, 955, 986,
  0, 0, 774, 789, 615, 0, 626, 417, 436, 0, 0, 605, 607, 824, 0, 789, 428, 429, 0, 0, 614, 625,
  404, 0, 414, 0, 604, 647, 796, 0, 797, 448, 420, 0, 0, 626, 603, 787, 0, 809, 616, 627, 0, 0,
  602, 641, 414, 0, 424, 247, 253, 0, 0, 419, 410, 412, 0, 402, 624, 611, 0, 0, 428, 411, 625, 603,
  0, 0, 429, 409, 0, 238, 248, 417, 0, 414, 404, 418, 0, 0, 251, 245, 434, 0, 421, 246, 259, 0,
  430, 420, 0, 621, 0, 617, 427, 465, 0, 0, 244, 249, 426, 0, 422, 420, 413, 0, 0, 607, 617, 631,
  0, 619, 405, 424, 0, 0, 627, 612, 810, 0, 811, 250, 0, 256, 421, 428, 0, 0, 602, 608, 432, 0,
  415, 0, 448, 435, 0, 429, 417, 623, 626, 0, 0, 405, 411, 0, 241, 257, 410, 0, 410]

theorem paths_eq : openPaths subDepth (top 48) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 48) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 8 10 14 16 17 18 20 21 25 26 30 33 34 38 40 46 48 51 55 56 60 64 66
  69 70 73 78 82 86 89 91 95 96 98 99 100 103 104 105 107 108 109 112 113 114
  116 118 122 123 125 126 130 131 134 137 138 140 141 145 146 147 149 150 151
  154 155 158 163 165 168 169 173 175 179 183 186 191 195 199 203 205 210 213
  217 218 219 221 223 227 228 230 233 238 239 242 245 248 250 254 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 48) :=
  covered_of_runs_from hV (top_valid 48) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part048
