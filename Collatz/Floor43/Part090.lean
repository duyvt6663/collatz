import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 90 of 290 (202 runs). -/

namespace Collatz.Floor43.Part090

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 192, 448, 288, 160, 416, 48, 304, 368, 240, 496, 72, 328, 168, 424, 104, 360,
  232, 1, 257, 129, 65, 321, 225, 481, 265, 137, 393, 201, 457, 25, 281, 153, 409, 89, 345, 57,
  313, 185, 3, 259, 131, 387, 67, 323, 195, 451, 35, 291, 355, 227, 483, 11, 267, 139, 395, 75,
  331, 203, 459, 43, 299, 171, 427, 107, 363, 491, 27, 283, 155, 411, 91, 347, 219, 475, 59, 187,
  443, 251, 507, 47, 303, 367, 239, 495, 287, 159, 415, 223, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  626, 621, 0, 0, 822, 783, 429, 0, 430, 601, 622, 0, 639, 600, 0, 0, 409, 411, 415, 416, 0, 0,
  406, 423, 609, 0, 622, 256, 257, 0, 0, 426, 438, 422, 0, 417, 418, 420, 0, 0, 629, 612, 240, 241,
  0, 0, 430, 415, 430, 411, 0, 0, 245, 246, 448, 0, 459, 614, 609, 0, 0, 426, 422, 0, 447, 417,
  606, 0, 630, 414, 413, 0, 410, 0, 415, 247, 258, 0, 455, 403, 0, 0, 261, 246, 0, 416, 409, 433,
  0, 454, 640, 604, 0, 429, 419, 0, 0, 244, 257, 0, 402, 412, 625, 0, 628, 787, 800, 0, 0, 606,
  617, 615, 0, 591, 422, 414, 0, 415, 404, 0, 0, 628, 610, 422, 0, 411, 413, 412, 0, 0, 602, 603,
  408, 0, 421, 259, 246, 0, 0, 626, 638, 793, 0, 786, 415, 402, 0, 0, 615, 627, 255, 0, 252, 420,
  421, 0, 0, 425, 453, 420, 0, 426, 636, 602, 0, 636, 0, 654, 789, 797, 0, 0, 418, 418, 603, 0,
  609, 608, 642, 0, 0, 781, 787, 822, 0, 789, 954, 956, 0, 0, 431, 423, 607, 0, 599, 782, 782, 0,
  0, 629, 620, 628, 0, 632, 430, 429, 0, 416, 0, 423, 820, 791, 0, 0, 632, 616, 619, 0, 607, 414,
  431, 0, 0, 246, 251, 422, 0, 426, 435, 405, 0, 0, 621, 611, 409, 0, 411, 0, 618, 628, 414, 0,
  400, 247, 0, 249, 413, 444, 0, 246, 0, 250, 423, 437, 0, 0, 413, 443, 405, 0, 408, 602, 624, 0,
  430, 0, 435, 424, 432, 0, 0, 625, 633, 0, 437, 407, 263, 0, 240, 416, 407, 0, 0, 252, 250, 609,
  0, 621, 419, 423, 0, 0, 456, 418, 611, 0, 607, 805, 785, 0, 0, 604, 627]

theorem paths_eq : openPaths subDepth (top 90) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 90) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 9 10 12 13 17 19 23 26 31 33 36 40 41 46 48 53 57 58 62 65 68
  70 74 78 83 87 90 91 94 100 102 104 105 106 109 110 111 113 115 118 122 125
  127 131 134 139 140 141 143 144 148 149 153 157 159 162 163 165 167 168 169
  172 174 176 177 178 181 182 183 185 186 187 190 192 194 195 196 199 200 201
  203 205 209 210 211 214 215 216 218 220 225 228 232 233 236 239 242 246 251
  256 258 261 262 266 268 272 275 279 284 287 289 293 296 297 298 301 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 90) :=
  covered_of_runs_from hV (top_valid 90) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part090
