import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 22 of 93 (222 runs). -/

namespace Collatz.Floor41.Part022

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  20, 276, 148, 52, 308, 116, 372, 500, 12, 268, 140, 396, 204, 460, 28, 284, 156, 412, 348, 220,
  476, 60, 316, 188, 444, 124, 380, 252, 508, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 162,
  418, 98, 354, 18, 274, 146, 402, 82, 338, 210, 466, 50, 306, 178, 434, 114, 370, 242, 498, 10,
  266, 394, 202, 458, 42, 170, 426, 26, 282, 154, 410, 346, 218, 474, 58, 314, 186, 442, 122, 378,
  250, 506, 70, 326, 454, 294, 166, 422, 102, 358, 14, 270, 142, 78, 334, 206, 462, 46, 302, 174,
  430, 110, 366, 238, 494, 62, 318, 190, 446, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 257, 251, 430, 0, 440, 250, 298, 0, 260, 260, 0, 0, 480, 438, 0, 455, 455, 653, 0, 645, 0,
  480, 451, 436, 0, 438, 682, 652, 0, 0, 271, 287, 449, 0, 460, 464, 0, 437, 255, 286, 0, 645, 638,
  0, 0, 435, 455, 449, 0, 438, 272, 258, 0, 271, 0, 252, 261, 262, 0, 0, 436, 430, 867, 0, 866,
  648, 650, 0, 0, 422, 433, 658, 0, 651, 434, 429, 0, 0, 638, 660, 254, 0, 261, 474, 441, 0, 0,
  659, 645, 435, 0, 434, 445, 433, 0, 0, 273, 284, 647, 0, 649, 444, 443, 0, 0, 871, 873, 655, 0,
  644, 309, 254, 0, 0, 427, 446, 682, 0, 638, 436, 446, 0, 0, 456, 444, 276, 0, 260, 433, 0, 429,
  654, 654, 0, 0, 644, 648, 858, 0, 876, 935, 850, 0, 0, 652, 632, 838, 0, 858, 1017, 1090, 0, 0,
  475, 441, 256, 0, 242, 465, 476, 0, 0, 647, 636, 889, 0, 833, 675, 645, 0, 0, 456, 444, 637, 0,
  645, 441, 437, 0, 0, 652, 642, 446, 457, 0, 456, 449, 0, 0, 250, 274, 263, 0, 266, 0, 471, 435,
  248, 0, 245, 0, 632, 668, 448, 0, 445, 450, 435, 0, 0, 261, 256, 250, 251, 0, 0, 250, 272, 427,
  0, 462, 849, 872, 0, 0, 667, 650, 462, 0, 457, 645, 638, 0, 0, 463, 460, 675, 0, 663, 259, 255,
  0, 0, 434, 455, 426, 439, 0, 0, 269, 261, 264, 278, 0, 444, 0, 450, 646, 653, 0, 0, 436, 433,
  445, 0, 463, 267, 272, 0, 0, 265, 267, 430, 0, 449, 260, 263, 0, 453, 0, 458, 672, 659, 0, 0,
  254, 258, 441, 0, 458, 246, 279, 0, 0, 458, 436, 653, 0, 649, 434, 444, 0, 0, 666, 666, 871, 0,
  846, 661, 656, 0, 0, 436, 453, 0, 661, 647, 434, 0, 463, 461, 462, 0, 0, 276, 271, 0, 255, 285,
  451, 0, 432]

theorem paths_eq : openPaths subDepth (top 22) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 22) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 14 17 20 23 26 28 32 35 38 42 43 47 50 54 61 63 65 66 67 71 74 76 80
  83 85 89 92 94 99 101 103 106 107 108 110 112 117 119 121 125 129 132 133
  136 137 138 140 141 142 145 146 147 149 150 151 154 156 160 164 165 167 168
  169 173 176 178 182 184 187 192 197 202 203 206 208 213 219 222 223 226 227
  230 232 236 239 241 246 251 255 258 259 263 266 271 275 279 282 283 287 291
  296 299 301 305 306 308 309 310 314 317 320 322 328 332 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 22) :=
  covered_of_runs_from hV (top_valid 22) paths_eq (by decide) (by decide)
    (fun i hi => a117 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part022
