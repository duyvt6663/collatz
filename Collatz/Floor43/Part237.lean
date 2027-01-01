import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 237 of 290 (202 runs). -/

namespace Collatz.Floor43.Part237

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  194, 450, 34, 290, 354, 226, 482, 170, 426, 106, 362, 490, 26, 282, 410, 58, 314, 122, 378, 250,
  506, 169, 425, 105, 361, 489, 25, 281, 409, 89, 345, 57, 313, 185, 441, 121, 377, 249, 505, 5,
  261, 133, 389, 69, 325, 197, 453, 37, 293, 165, 421, 101, 229, 485, 21, 277, 149, 405, 85, 341,
  213, 469, 53, 309, 181, 117, 373, 157, 413, 93, 349, 477, 61, 317, 189, 445, 125, 381, 253, 509,
  3, 259, 387, 67, 323, 19, 275, 147, 403, 211, 467, 307, 179, 435, 91, 347, 187, 443, 123, 379,
  251]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  255, 242, 0, 0, 413, 421, 265, 0, 245, 456, 417, 0, 0, 430, 416, 421, 0, 410, 628, 640, 0, 250,
  249, 0, 0, 413, 455, 618, 0, 607, 412, 412, 0, 442, 0, 424, 614, 633, 0, 0, 491, 412, 436, 426,
  0, 409, 0, 420, 597, 613, 0, 644, 604, 0, 0, 792, 792, 413, 0, 423, 607, 632, 0, 245, 0, 233,
  421, 421, 0, 0, 636, 640, 411, 0, 423, 0, 420, 417, 599, 0, 624, 411, 420, 0, 432, 0, 408, 252,
  249, 0, 0, 422, 402, 0, 416, 411, 610, 0, 616, 408, 423, 0, 0, 261, 259, 628, 0, 610, 781, 798,
  0, 0, 416, 403, 604, 0, 618, 605, 610, 0, 0, 413, 449, 624, 0, 623, 805, 777, 0, 0, 982, 958,
  799, 0, 788, 603, 652, 0, 0, 818, 783, 649, 0, 610, 789, 784, 0, 0, 402, 418, 660, 0, 607, 445,
  425, 0, 598, 0, 604, 414, 417, 0, 0, 409, 424, 611, 0, 621, 806, 795, 0, 0, 632, 596, 601, 0,
  608, 412, 411, 0, 0, 255, 252, 420, 0, 416, 422, 441, 0, 0, 648, 614, 427, 0, 442, 0, 425, 423,
  255, 0, 268, 246, 0, 241, 417, 404, 0, 0, 608, 613, 427, 0, 444, 0, 421, 428, 631, 0, 612, 427,
  411, 0, 0, 597, 658, 807, 0, 780, 409, 428, 0, 0, 643, 669, 417, 0, 426, 252, 247, 0, 0, 618,
  591, 450, 0, 438, 0, 407, 412, 252, 0, 255, 463, 428, 0, 604, 0, 600, 770, 808, 0, 0, 429, 407,
  630, 0, 636, 615, 0, 618, 411, 426, 0, 413, 0, 420, 420, 408, 0, 0, 612, 623, 247, 0, 251, 407,
  413, 0, 426, 0, 434, 244, 258, 0, 0, 423, 421, 632, 0, 606, 420, 420, 0]

theorem paths_eq : openPaths subDepth (top 237) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 237) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 13 15 18 19 25 27 29 31 35 37 41 43 47 49 51 52 55 56 57 60 61 66 70
  71 74 77 80 82 86 91 94 96 98 100 105 107 108 109 112 114 116 117 118 122
  125 126 127 130 131 132 134 135 136 139 140 141 143 144 145 148 150 152 154
  158 160 164 167 168 169 172 173 174 176 178 183 186 190 191 194 197 201 205
  209 212 215 218 220 224 225 227 228 232 233 236 241 242 245 248 252 255 257
  258 259 262 264 266 267 269 271 275 277 281 285 288 292 297 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 237) :=
  covered_of_runs_from hV (top_valid 237) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part237
