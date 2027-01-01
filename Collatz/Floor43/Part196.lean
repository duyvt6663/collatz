import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 196 of 290 (202 runs). -/

namespace Collatz.Floor43.Part196

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 416, 96, 352, 176, 432, 112, 368, 496, 4, 260, 132,
  388, 68, 324, 196, 452, 164, 420, 100, 356, 484, 12, 268, 140, 396, 76, 332, 204, 460, 44, 300,
  172, 428, 108, 236, 492, 28, 284, 156, 412, 92, 348, 220, 476, 60, 316, 188, 124, 380, 258, 130,
  386, 194, 450, 98, 354, 10, 266, 394, 74, 330, 26, 282, 154, 410, 218, 474, 314, 186, 442, 1,
  257, 129, 385, 65, 321, 33, 289, 417, 177, 433, 113, 369, 497, 201, 457, 41, 297, 361, 233, 489]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  657, 622, 0, 0, 403, 447, 617, 0, 609, 810, 801, 0, 0, 421, 408, 606, 0, 591, 432, 440, 0, 0,
  249, 241, 644, 0, 632, 413, 421, 0, 419, 0, 430, 238, 239, 0, 0, 424, 430, 243, 0, 245, 406, 414,
  0, 0, 630, 615, 444, 0, 435, 0, 424, 418, 0, 238, 246, 420, 0, 421, 411, 436, 0, 0, 623, 624,
  616, 0, 612, 418, 418, 0, 0, 619, 626, 778, 0, 783, 253, 0, 250, 400, 412, 0, 0, 639, 606, 414,
  0, 444, 0, 418, 414, 620, 647, 0, 0, 425, 440, 604, 0, 632, 826, 797, 0, 0, 968, 1002, 776, 0,
  791, 639, 612, 0, 0, 828, 821, 612, 0, 615, 797, 775, 0, 0, 417, 407, 608, 0, 630, 421, 428, 0,
  617, 0, 624, 410, 411, 0, 0, 413, 440, 611, 0, 635, 786, 793, 0, 0, 626, 610, 601, 0, 619, 426,
  420, 0, 0, 248, 241, 426, 0, 419, 414, 423, 0, 0, 609, 612, 426, 0, 429, 0, 434, 403, 236, 0,
  241, 420, 419, 0, 0, 413, 413, 613, 0, 625, 421, 0, 447, 241, 250, 0, 250, 0, 231, 415, 406, 0,
  0, 613, 614, 412, 0, 448, 0, 403, 426, 241, 0, 255, 407, 420, 0, 615, 0, 615, 780, 792, 0, 0,
  408, 434, 650, 0, 619, 611, 0, 627, 411, 409, 0, 414, 0, 435, 426, 419, 0, 0, 613, 614, 0, 614,
  626, 440, 0, 409, 598, 616, 0, 0, 856, 787, 427, 0, 415, 678, 637, 0, 632, 614, 0, 0, 420, 430,
  423, 415, 0, 275, 245, 0, 0, 430, 418, 618, 0, 617, 425, 434, 0, 437, 0, 430, 245, 237, 0, 0,
  428, 422, 257, 0, 260, 412, 411, 0, 0, 439, 434, 409, 0, 423, 601, 645, 0]

theorem paths_eq : openPaths subDepth (top 196) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 196) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 8 9 10 13 15 17 19 24 26 28 32 37 41 46 47 50 53 57 60 64 65 66 68
  70 74 75 77 80 85 86 89 92 94 98 101 102 103 106 107 108 110 111 112 115
  116 117 119 120 121 124 126 128 130 134 136 140 143 144 145 148 149 150 152
  154 159 162 166 167 170 173 177 181 183 185 188 192 196 200 203 206 210 213
  215 216 217 220 222 224 225 227 229 233 235 239 241 242 245 247 250 251 252
  255 256 258 259 263 265 271 273 275 277 281 286 290 295 297 300 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 196) :=
  covered_of_runs_from hV (top_valid 196) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part196
