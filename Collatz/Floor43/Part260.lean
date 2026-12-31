import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 260 of 290 (174 runs). -/

namespace Collatz.Floor43.Part260

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  9, 265, 137, 393, 73, 329, 201, 457, 41, 297, 169, 105, 361, 185, 441, 121, 377, 249, 133, 389,
  69, 325, 453, 37, 293, 165, 421, 101, 357, 229, 485, 21, 277, 149, 405, 85, 341, 213, 469, 53,
  309, 181, 437, 373, 245, 501, 13, 269, 141, 397, 77, 333, 205, 461, 173, 429, 109, 365, 237, 157,
  413, 317, 189, 445, 253, 509, 67, 195, 451, 35, 291, 163, 419, 227, 483, 19, 275, 147, 83, 339,
  11, 139, 395, 203, 459, 107, 363]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 405, 405, 624, 0, 616, 787, 806, 0, 0, 610, 604, 611, 0, 604, 417, 404, 0, 0, 259, 254, 431,
  0, 409, 416, 436, 0, 0, 629, 605, 420, 0, 417, 0, 426, 422, 252, 0, 242, 435, 446, 0, 0, 255,
  239, 420, 0, 421, 614, 607, 0, 0, 411, 429, 254, 0, 251, 462, 408, 0, 0, 621, 600, 417, 0, 436,
  0, 445, 405, 650, 0, 626, 421, 417, 0, 0, 650, 607, 806, 0, 768, 411, 410, 0, 0, 607, 649, 423,
  0, 427, 240, 269, 0, 0, 408, 417, 610, 0, 618, 810, 814, 0, 0, 597, 625, 788, 0, 776, 961, 982,
  0, 0, 792, 787, 626, 0, 602, 792, 797, 0, 0, 627, 603, 638, 0, 603, 434, 414, 0, 422, 0, 441,
  430, 420, 0, 0, 620, 621, 419, 0, 424, 241, 243, 0, 0, 623, 680, 417, 0, 423, 423, 429, 0, 0,
  649, 620, 774, 0, 779, 618, 634, 0, 425, 426, 0, 0, 243, 256, 449, 0, 425, 612, 635, 0, 0, 424,
  424, 278, 0, 236, 418, 425, 0, 410, 412, 0, 0, 419, 444, 605, 0, 639, 408, 0, 476, 246, 250, 0,
  407, 0, 424, 0, 607, 632, 413, 0, 413, 766, 805, 0, 0, 630, 632, 618, 0, 659, 412, 438, 0, 423,
  426, 0, 0, 604, 621, 409, 0, 419, 634, 631, 0, 0, 442, 405, 443, 448, 0, 0, 254, 255, 433, 428,
  0, 608, 0, 618, 413, 444, 0, 251, 251, 0, 0, 418, 423, 425, 431, 0, 0, 272, 242]

theorem paths_eq : openPaths subDepth (top 260) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 260) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 6 7 10 11 12 14 16 21 24 28 29 32 35 39 44 48 49 53 57 61 62 65 68
  71 73 77 78 80 81 85 86 89 94 96 98 99 100 103 104 105 107 108 109 112 113
  114 116 117 118 121 122 123 125 127 131 133 137 140 145 146 149 151 155 156
  158 159 160 163 168 171 172 176 180 183 187 189 191 194 198 202 203 206 207
  208 211 212 213 215 217 220 224 227 229 233 235 240 243 245 247 253 255 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 260) :=
  covered_of_runs_from hV (top_valid 260) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part260
