import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 15 of 93 (222 runs). -/

namespace Collatz.Floor41.Part015

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 97, 353, 225, 481, 17, 273, 81, 337, 209, 465,
  89, 345, 473, 313, 185, 441, 121, 377, 5, 261, 133, 389, 69, 325, 197, 453, 37, 293, 165, 421,
  101, 357, 229, 485, 21, 277, 149, 405, 85, 341, 213, 469, 53, 309, 181, 437, 117, 373, 13, 269,
  141, 397, 77, 333, 205, 461, 45, 301, 173, 429, 365, 237, 493, 29, 285, 413, 221, 477, 61, 189,
  445, 7, 135, 391, 71, 327, 39, 295, 167, 15, 271, 143, 399, 79, 335, 207, 463, 47, 303, 175, 431,
  367, 239, 495, 31, 287, 159, 415, 223, 479]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 445, 430, 647, 0, 642, 645, 640, 0, 0, 848, 846, 273, 0, 259, 439, 437, 0, 0, 649, 666, 450,
  0, 466, 255, 257, 0, 0, 441, 456, 264, 0, 263, 0, 458, 441, 660, 0, 631, 261, 257, 0, 0, 440,
  442, 431, 0, 437, 254, 272, 0, 647, 634, 0, 0, 436, 439, 450, 0, 459, 266, 248, 0, 445, 0, 436,
  245, 254, 0, 268, 0, 262, 0, 460, 440, 652, 0, 653, 430, 449, 0, 0, 437, 447, 249, 0, 257, 641,
  0, 647, 439, 451, 0, 0, 854, 866, 638, 0, 665, 431, 451, 0, 0, 268, 282, 466, 0, 446, 641, 667,
  0, 0, 446, 451, 671, 0, 652, 651, 635, 0, 0, 850, 840, 831, 0, 834, 644, 647, 0, 0, 888, 842,
  1033, 0, 1036, 663, 668, 0, 0, 468, 442, 443, 0, 452, 265, 259, 0, 0, 637, 651, 450, 0, 445, 882,
  858, 0, 0, 685, 642, 251, 0, 246, 440, 449, 0, 0, 665, 638, 439, 0, 440, 456, 458, 0, 0, 262,
  263, 0, 455, 431, 265, 0, 258, 438, 433, 0, 0, 659, 647, 870, 0, 840, 656, 649, 0, 0, 433, 462,
  659, 0, 653, 640, 648, 0, 0, 428, 447, 435, 0, 456, 274, 267, 0, 276, 0, 261, 257, 276, 0, 0,
  448, 437, 446, 0, 425, 662, 643, 0, 455, 0, 473, 438, 0, 456, 262, 253, 0, 0, 266, 252, 443, 430,
  0, 0, 274, 256, 0, 435, 436, 430, 463, 0, 0, 638, 664, 262, 0, 269, 440, 474, 0, 267, 256, 0, 0,
  443, 445, 251, 0, 254, 477, 469, 0, 0, 253, 250, 441, 0, 432, 644, 680, 0, 0, 870, 862, 642, 0,
  645, 447, 452, 0, 0, 673, 691, 664, 0, 644, 435, 433, 0, 0, 448, 443, 265, 0, 250, 0, 255, 253,
  268, 0, 263, 457, 438, 0, 0, 456, 448, 640, 0, 682, 261, 251, 0, 0, 433, 435, 0, 450, 443, 301,
  0, 265]

theorem paths_eq : openPaths subDepth (top 15) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 15) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 6 7 10 11 14 19 20 23 28 30 35 38 43 45 49 52 56 59 63 67 73 75 77
  79 83 87 89 91 94 95 96 98 100 105 108 109 113 116 117 118 121 122 123 125
  126 127 130 131 132 134 135 136 140 143 148 149 152 153 154 157 158 162 166
  167 170 172 178 182 187 188 189 191 192 193 197 200 201 202 206 209 213 220
  222 225 226 230 233 238 241 247 249 253 254 257 259 265 269 271 276 279 280
  283 284 285 287 289 293 294 296 298 302 307 312 316 318 320 322 328 330 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 15) :=
  covered_of_runs_from hV (top_valid 15) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part015
