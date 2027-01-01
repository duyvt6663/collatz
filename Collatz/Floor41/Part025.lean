import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 25 of 93 (222 runs). -/

namespace Collatz.Floor41.Part025

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  149, 405, 85, 213, 469, 117, 373, 245, 45, 301, 109, 365, 237, 493, 29, 285, 157, 413, 93, 349,
  221, 477, 61, 317, 445, 125, 381, 253, 509, 3, 259, 131, 387, 195, 451, 35, 291, 163, 419, 99,
  355, 227, 483, 19, 275, 147, 403, 83, 339, 211, 467, 51, 307, 179, 435, 115, 371, 243, 499, 11,
  267, 139, 43, 299, 107, 363, 491, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 443, 123, 379,
  251, 507, 7, 263, 391, 199, 455, 39, 167, 423, 15, 271, 143, 399, 79, 335, 207, 463, 47, 303,
  175, 431, 111, 367, 239, 31, 287, 159, 415, 95, 351]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  256, 0, 266, 442, 457, 0, 0, 453, 444, 437, 441, 0, 0, 654, 637, 249, 246, 0, 0, 439, 449, 256,
  0, 276, 271, 282, 0, 0, 454, 482, 0, 432, 459, 657, 0, 639, 258, 260, 0, 0, 448, 449, 652, 0,
  654, 432, 436, 0, 0, 843, 844, 635, 0, 639, 449, 450, 0, 0, 268, 280, 454, 0, 477, 629, 653, 0,
  0, 440, 438, 277, 0, 261, 0, 266, 261, 653, 0, 645, 436, 472, 0, 0, 443, 444, 261, 0, 255, 441,
  441, 0, 0, 678, 637, 284, 0, 252, 462, 436, 0, 438, 439, 0, 0, 259, 248, 647, 0, 637, 844, 858,
  0, 0, 657, 672, 445, 0, 449, 647, 663, 0, 0, 439, 438, 450, 0, 429, 254, 251, 0, 0, 658, 659,
  428, 0, 443, 429, 449, 0, 0, 253, 278, 670, 0, 649, 433, 436, 0, 0, 862, 845, 678, 0, 658, 1049,
  1036, 0, 0, 847, 870, 833, 0, 888, 641, 660, 0, 0, 449, 437, 651, 0, 645, 650, 659, 0, 0, 857,
  899, 272, 0, 257, 436, 447, 0, 0, 251, 262, 0, 249, 259, 450, 0, 439, 444, 0, 448, 670, 660, 0,
  440, 0, 452, 673, 647, 0, 0, 455, 457, 883, 0, 889, 663, 657, 0, 0, 442, 456, 255, 0, 268, 446,
  452, 0, 0, 684, 650, 452, 0, 462, 268, 272, 0, 250, 0, 269, 644, 627, 0, 0, 441, 444, 433, 0,
  474, 256, 254, 0, 0, 457, 453, 642, 0, 653, 0, 436, 443, 0, 427, 431, 283, 0, 251, 254, 274, 0,
  441, 0, 457, 265, 260, 0, 440, 445, 0, 0, 644, 665, 266, 0, 243, 443, 452, 0, 0, 428, 449, 642,
  0, 653, 691, 655, 0, 0, 878, 863, 447, 0, 432, 250, 281, 0, 0, 457, 428, 673, 0, 647, 249, 247,
  0, 0, 438, 461, 253, 0, 259, 0, 252, 271, 442, 0, 480, 651, 668, 0, 0, 437, 435, 426, 0, 436,
  256, 261, 0]

theorem paths_eq : openPaths subDepth (top 25) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 25) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 10 14 19 23 28 31 33 35 40 42 44 46 49 50 51 53 55 60 63 64 68 73 75
  77 79 83 87 91 92 95 99 104 107 108 109 112 113 116 118 122 125 130 131 134
  136 141 143 145 148 149 150 152 153 154 157 158 159 161 162 163 167 170 171
  172 175 176 177 181 187 191 194 196 200 202 206 207 209 210 211 215 219 223
  224 227 231 234 235 239 242 247 249 251 254 257 261 266 270 274 275 278 283
  285 287 288 289 292 293 294 298 302 305 310 314 318 321 322 326 329 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 25) :=
  covered_of_runs_from hV (top_valid 25) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part025
