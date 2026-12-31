import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 146 of 290 (202 runs). -/

namespace Collatz.Floor43.Part146

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  6, 262, 134, 390, 198, 454, 38, 166, 422, 54, 310, 118, 246, 502, 78, 334, 174, 430, 110, 366,
  494, 1, 257, 321, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 273, 145, 401, 81, 337,
  209, 465, 49, 305, 177, 433, 113, 369, 241, 9, 265, 137, 393, 73, 329, 201, 457, 41, 297, 105,
  233, 489, 5, 261, 133, 389, 69, 325, 197, 453, 37, 165, 421, 229, 485, 53, 309, 117, 245, 501, 7,
  263, 391, 71, 327, 231, 487, 15, 143, 399, 207, 463, 31, 287, 159, 415, 95, 351, 63, 319, 447]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 799, 794, 613, 0, 604, 612, 641, 0, 0, 443, 422, 0, 431, 411, 663, 0, 642, 433, 407, 0, 598,
  0, 605, 408, 418, 0, 0, 412, 424, 244, 0, 265, 428, 0, 422, 0, 604, 616, 428, 0, 425, 0, 413,
  419, 243, 0, 238, 0, 242, 246, 427, 0, 432, 613, 590, 0, 0, 431, 416, 422, 436, 0, 248, 0, 243,
  424, 427, 0, 0, 437, 419, 432, 0, 416, 603, 604, 0, 0, 629, 612, 792, 0, 813, 413, 433, 0, 0,
  634, 617, 418, 0, 432, 241, 237, 0, 0, 637, 613, 415, 0, 414, 843, 817, 0, 0, 607, 632, 612, 0,
  643, 414, 446, 0, 0, 835, 780, 619, 0, 602, 962, 953, 0, 0, 797, 771, 609, 0, 612, 416, 424, 0,
  0, 613, 603, 787, 0, 772, 440, 423, 0, 0, 600, 634, 419, 0, 417, 0, 612, 602, 422, 0, 427, 246,
  249, 0, 0, 423, 422, 821, 0, 801, 638, 617, 0, 0, 639, 615, 417, 0, 401, 418, 421, 0, 0, 249,
  263, 0, 421, 400, 618, 631, 0, 0, 411, 418, 806, 803, 0, 0, 609, 612, 599, 0, 621, 427, 418, 0,
  0, 241, 242, 416, 0, 418, 426, 413, 0, 0, 606, 597, 416, 0, 450, 0, 601, 638, 424, 0, 441, 247,
  0, 262, 423, 422, 0, 428, 414, 0, 0, 260, 266, 0, 419, 420, 613, 603, 0, 0, 412, 422, 639, 0,
  617, 431, 409, 0, 412, 0, 421, 238, 246, 0, 0, 405, 451, 0, 242, 252, 410, 0, 418, 0, 420, 416,
  634, 622, 0, 0, 426, 425, 0, 250, 243, 421, 0, 415, 633, 0, 635, 413, 427, 0, 0, 610, 608, 787,
  0, 799, 430, 421, 0, 0, 613, 624, 0, 623, 625, 402, 0, 412, 0, 448, 440]

theorem paths_eq : openPaths subDepth (top 146) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 146) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 5 6 7 11 14 17 19 23 25 29 33 37 38 41 44 50 54 55 59 61 66 70 72
  75 76 79 80 81 83 84 88 89 92 97 98 101 102 103 106 107 108 110 112 115 116
  117 119 120 121 124 125 126 128 130 134 135 137 138 142 143 146 149 152 157
  159 161 162 163 166 167 170 172 178 180 181 185 186 187 190 191 192 194 196
  201 204 208 209 212 215 218 222 225 230 234 235 239 242 244 248 253 257 262
  264 265 269 273 276 278 280 284 285 287 288 292 293 295 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 146) :=
  covered_of_runs_from hV (top_valid 146) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part146
