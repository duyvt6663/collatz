import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 234 of 290 (202 runs). -/

namespace Collatz.Floor43.Part234

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  22, 150, 406, 214, 470, 118, 374, 78, 206, 462, 46, 302, 174, 430, 238, 494, 30, 286, 158, 94,
  350, 17, 273, 145, 81, 337, 49, 305, 177, 433, 113, 369, 241, 497, 9, 265, 137, 393, 73, 329,
  201, 457, 41, 297, 361, 233, 489, 281, 153, 409, 89, 345, 217, 473, 57, 313, 185, 441, 121, 377,
  249, 505, 13, 269, 77, 205, 461, 45, 301, 173, 429, 109, 365, 237, 493, 29, 285, 157, 93, 349,
  135, 391, 71, 327, 199, 455, 103, 359, 487, 55, 183, 439, 247, 503, 15, 271, 47, 303, 431, 111,
  367]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  424, 419, 0, 620, 0, 607, 416, 420, 0, 247, 240, 0, 0, 412, 435, 421, 417, 0, 0, 239, 254, 429,
  0, 419, 0, 631, 604, 426, 0, 417, 787, 807, 0, 0, 601, 648, 630, 0, 617, 457, 435, 0, 407, 430,
  0, 0, 624, 607, 427, 0, 423, 605, 606, 0, 0, 407, 407, 419, 426, 0, 0, 240, 240, 0, 423, 421,
  637, 0, 605, 415, 429, 0, 422, 0, 424, 251, 268, 0, 608, 612, 0, 0, 429, 436, 251, 0, 255, 455,
  466, 0, 0, 777, 806, 621, 0, 615, 642, 605, 0, 0, 430, 426, 428, 0, 422, 611, 599, 0, 0, 403,
  412, 249, 0, 240, 630, 613, 0, 0, 821, 785, 410, 0, 416, 654, 604, 0, 0, 253, 241, 420, 0, 419,
  428, 423, 0, 0, 412, 428, 629, 0, 610, 0, 417, 422, 441, 0, 425, 608, 615, 0, 0, 617, 610, 429,
  0, 417, 637, 624, 0, 0, 806, 802, 799, 0, 806, 617, 610, 0, 0, 617, 603, 428, 0, 409, 809, 854,
  0, 0, 610, 600, 984, 0, 976, 794, 792, 0, 413, 437, 0, 0, 251, 243, 0, 411, 432, 617, 624, 0, 0,
  427, 409, 795, 0, 796, 621, 614, 0, 0, 637, 611, 431, 0, 418, 245, 247, 0, 0, 422, 430, 409, 0,
  419, 618, 608, 0, 0, 424, 418, 639, 0, 610, 417, 407, 0, 430, 0, 413, 250, 248, 0, 436, 0, 420,
  617, 641, 0, 0, 611, 612, 411, 0, 409, 637, 616, 0, 0, 805, 791, 601, 604, 0, 0, 423, 401, 424,
  423, 0, 428, 418, 0, 623, 0, 647, 427, 426, 0, 235, 261, 0, 0, 421, 430, 432, 0, 417, 250, 236,
  0, 0, 614, 612, 420, 0, 421, 0, 430, 438, 257, 0, 246, 414, 423, 0]

theorem paths_eq : openPaths subDepth (top 234) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 234) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 13 15 20 25 26 29 30 31 34 35 36 38 40 43 47 50 52 56 58 64 66 68
  70 74 78 79 83 87 91 92 93 95 96 97 101 104 106 110 114 115 118 119 120 123
  124 129 132 136 138 140 143 146 148 151 152 155 157 160 161 162 164 165 166
  169 170 173 174 175 178 179 180 182 183 184 186 191 195 196 200 201 203 204
  205 208 209 212 217 219 222 223 227 230 232 236 240 243 244 247 248 251 253
  256 257 258 259 263 265 268 272 274 280 282 286 290 293 296 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 234) :=
  covered_of_runs_from hV (top_valid 234) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part234
