import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 131 of 290 (202 runs). -/

namespace Collatz.Floor43.Part131

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  256, 128, 384, 192, 448, 16, 272, 144, 400, 80, 336, 48, 304, 176, 216, 472, 56, 312, 120, 248,
  504, 17, 145, 401, 209, 465, 113, 369, 73, 201, 457, 41, 297, 169, 425, 233, 489, 25, 281, 153,
  89, 345, 19, 275, 147, 403, 83, 339, 211, 467, 179, 435, 115, 371, 243, 139, 395, 75, 331, 459,
  43, 299, 171, 427, 107, 363, 235, 491, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 187, 443,
  379, 251, 507, 15, 271, 143, 399, 79, 335, 207, 463, 47, 303, 175, 111, 367, 191, 447, 127, 383,
  255]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 447, 428, 406, 0, 424, 624, 635, 0, 425, 421, 0, 0, 266, 262, 0, 408, 442, 642, 0, 615, 797,
  809, 0, 0, 619, 612, 629, 0, 655, 428, 420, 0, 433, 426, 0, 0, 620, 643, 405, 0, 418, 429, 416,
  0, 0, 252, 250, 452, 0, 430, 240, 245, 0, 465, 414, 0, 601, 0, 634, 427, 406, 0, 425, 0, 420, 0,
  620, 631, 435, 0, 434, 272, 0, 253, 424, 423, 0, 414, 0, 441, 241, 249, 0, 0, 419, 418, 601, 597,
  0, 0, 418, 432, 766, 0, 794, 653, 627, 0, 0, 623, 623, 445, 0, 418, 439, 0, 407, 605, 617, 0, 0,
  429, 421, 610, 0, 648, 409, 446, 0, 427, 0, 420, 249, 234, 0, 0, 457, 410, 265, 0, 246, 596, 615,
  0, 0, 443, 419, 446, 0, 415, 614, 633, 0, 0, 780, 790, 604, 0, 619, 434, 0, 427, 246, 238, 0, 0,
  432, 421, 606, 0, 615, 420, 445, 0, 0, 262, 257, 424, 0, 442, 605, 632, 0, 0, 416, 406, 428, 429,
  0, 0, 597, 602, 440, 0, 426, 611, 607, 0, 0, 776, 774, 419, 0, 414, 617, 623, 0, 0, 415, 425,
  250, 0, 242, 420, 409, 0, 0, 624, 619, 801, 0, 778, 650, 650, 0, 0, 786, 808, 950, 0, 991, 797,
  787, 0, 0, 627, 653, 799, 0, 785, 653, 629, 0, 0, 607, 644, 421, 0, 431, 0, 406, 405, 403, 0,
  417, 586, 622, 0, 415, 413, 0, 0, 654, 607, 781, 0, 801, 606, 609, 0, 0, 621, 621, 411, 0, 409,
  253, 242, 0, 0, 420, 412, 405, 0, 427, 622, 632, 0, 0, 425, 451, 416, 421, 0, 0, 235, 244, 415,
  0, 422, 246, 251, 0, 0, 424, 420, 608, 0, 641, 454, 415, 0]

theorem paths_eq : openPaths subDepth (top 131) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 131) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 7 10 16 18 20 21 22 25 26 27 29 31 34 38 41 43 48 52 57 59 61 65 68
  71 75 78 82 87 88 92 93 95 96 97 100 101 104 107 109 113 116 118 122 127
  131 133 137 140 142 145 146 147 149 152 157 159 161 163 168 171 172 176 178
  182 185 187 190 191 192 195 196 200 204 208 209 210 212 213 214 217 218 219
  221 222 223 226 227 228 230 231 232 235 236 239 242 245 247 250 254 255 257
  258 259 262 263 266 271 273 276 277 281 283 288 292 297 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 131) :=
  covered_of_runs_from hV (top_valid 131) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part131
