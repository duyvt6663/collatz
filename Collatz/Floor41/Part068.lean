import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 68 of 93 (222 runs). -/

namespace Collatz.Floor41.Part068

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 129, 385, 161, 417, 353, 225, 481, 9, 265, 137, 393, 73, 329, 201, 41, 297, 169, 425, 105,
  361, 233, 489, 57, 313, 121, 377, 249, 505, 5, 261, 69, 325, 453, 101, 229, 485, 21, 277, 405,
  85, 341, 213, 469, 53, 309, 181, 437, 117, 373, 245, 501, 13, 269, 141, 397, 77, 333, 205, 461,
  45, 301, 173, 429, 109, 365, 237, 493, 157, 413, 93, 349, 221, 477, 61, 317, 189, 445, 125, 381,
  253, 509, 7, 263, 71, 327, 199, 455, 23, 279, 407, 87, 343, 215, 471, 55, 311, 183, 439, 119,
  375, 247, 503, 79, 335, 207, 47, 175, 431, 111, 367]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  250, 0, 271, 0, 451, 439, 259, 0, 247, 434, 437, 0, 0, 257, 269, 437, 446, 0, 0, 654, 669, 435,
  0, 440, 0, 439, 442, 270, 0, 258, 424, 445, 0, 0, 646, 657, 260, 0, 249, 463, 450, 0, 0, 258,
  256, 446, 430, 0, 0, 651, 652, 686, 0, 649, 853, 838, 0, 0, 264, 265, 458, 0, 445, 643, 654, 0,
  0, 446, 452, 0, 433, 450, 264, 0, 254, 637, 0, 654, 441, 455, 0, 0, 450, 455, 259, 0, 255, 251,
  261, 0, 0, 429, 463, 0, 449, 444, 644, 0, 649, 0, 447, 445, 256, 257, 0, 450, 0, 458, 248, 247,
  0, 0, 434, 458, 252, 0, 262, 0, 260, 260, 654, 0, 678, 451, 438, 0, 0, 442, 428, 262, 0, 258,
  465, 451, 0, 0, 255, 262, 448, 0, 445, 648, 629, 0, 0, 853, 855, 651, 0, 648, 440, 433, 0, 0,
  649, 656, 1035, 0, 1021, 875, 889, 0, 0, 851, 858, 656, 0, 670, 452, 438, 0, 0, 646, 635, 642, 0,
  632, 851, 833, 0, 0, 654, 649, 436, 0, 437, 832, 872, 0, 0, 657, 663, 431, 0, 430, 278, 253, 0,
  0, 445, 459, 651, 0, 641, 462, 0, 435, 257, 249, 0, 0, 256, 254, 446, 0, 456, 685, 660, 0, 0,
  437, 445, 635, 0, 644, 445, 447, 0, 0, 453, 435, 283, 0, 270, 629, 649, 0, 0, 459, 451, 887, 0,
  858, 655, 634, 0, 259, 0, 256, 439, 444, 0, 457, 430, 0, 0, 674, 650, 263, 0, 253, 444, 437, 0,
  459, 433, 0, 0, 251, 273, 266, 253, 0, 0, 676, 692, 462, 0, 433, 449, 434, 0, 0, 254, 269, 438,
  0, 444, 258, 268, 0, 0, 433, 468, 652, 0, 641, 835, 856, 0, 0, 646, 666, 442, 0, 449, 630, 652,
  0, 261, 0, 258, 467, 450, 0, 0, 278, 252, 457, 434, 0, 445, 0, 447, 644, 641, 0, 0, 272, 266,
  432, 0, 453]

theorem paths_eq : openPaths subDepth (top 68) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 68) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 14 19 20 23 26 30 34 35 38 40 45 49 50 51 53 54 55 59 62 64 68 71 75
  77 79 83 87 92 95 98 101 105 109 114 120 122 124 128 132 136 140 142 145 146
  147 149 151 155 156 158 159 160 163 164 165 167 169 173 174 176 177 178 181
  182 185 186 187 190 191 194 199 201 203 206 211 215 217 221 224 226 230 234
  235 239 240 242 243 244 249 252 256 257 260 264 269 274 275 278 280 285 289
  293 296 297 298 301 302 305 307 311 313 318 321 324 325 329 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 68) :=
  covered_of_runs_from hV (top_valid 68) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part068
