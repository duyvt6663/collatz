import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 159 of 290 (202 runs). -/

namespace Collatz.Floor43.Part159

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 64, 320, 192, 448, 96, 352, 480, 48, 176, 432, 240, 496, 8, 264, 40, 296, 424, 104,
  360, 1, 257, 321, 193, 449, 161, 417, 137, 393, 73, 329, 457, 25, 281, 89, 345, 217, 473, 377,
  249, 505, 3, 259, 131, 387, 67, 323, 195, 451, 35, 163, 419, 227, 483, 11, 267, 139, 395, 75,
  331, 203, 459, 43, 299, 171, 107, 363, 235, 491, 27, 283, 155, 411, 91, 347, 219, 475, 187, 443,
  123, 379, 251, 47, 175, 431, 239, 495, 159, 415, 95, 351, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  431, 0, 435, 636, 617, 0, 0, 641, 605, 418, 0, 411, 602, 620, 0, 0, 783, 788, 608, 623, 0, 0,
  421, 445, 407, 410, 0, 425, 411, 0, 647, 0, 613, 429, 412, 0, 254, 246, 0, 0, 437, 433, 420, 0,
  418, 245, 254, 0, 0, 621, 602, 431, 0, 429, 0, 424, 414, 256, 0, 251, 406, 418, 0, 0, 249, 244,
  422, 0, 417, 407, 406, 0, 0, 414, 404, 630, 0, 614, 243, 0, 253, 426, 420, 0, 259, 0, 255, 433,
  417, 0, 0, 639, 624, 422, 0, 425, 0, 409, 418, 0, 419, 438, 618, 0, 602, 598, 0, 616, 783, 822,
  0, 0, 421, 413, 620, 0, 629, 416, 0, 431, 443, 438, 0, 0, 611, 637, 784, 796, 0, 0, 634, 607,
  616, 0, 625, 432, 415, 0, 0, 241, 243, 413, 0, 412, 437, 432, 0, 0, 625, 604, 409, 0, 411, 0,
  633, 604, 416, 0, 410, 258, 0, 264, 410, 419, 0, 809, 0, 774, 631, 595, 0, 0, 963, 985, 775, 0,
  783, 642, 631, 0, 0, 430, 407, 621, 0, 624, 788, 814, 0, 0, 420, 406, 637, 0, 621, 418, 417, 0,
  618, 0, 617, 790, 791, 0, 0, 449, 439, 643, 0, 652, 418, 425, 0, 0, 251, 253, 615, 0, 621, 442,
  430, 0, 0, 419, 431, 629, 0, 607, 812, 793, 0, 0, 623, 621, 0, 415, 412, 232, 0, 250, 401, 435,
  0, 0, 634, 625, 419, 0, 419, 420, 0, 417, 0, 618, 614, 412, 0, 434, 259, 0, 241, 417, 422, 0,
  251, 252, 0, 0, 402, 422, 625, 0, 608, 403, 429, 0, 429, 0, 432, 615, 608, 0, 0, 434, 411, 624,
  0, 646, 789, 774, 0, 0, 424, 424, 629, 0, 603, 421, 450, 0, 0, 237, 254]

theorem paths_eq : openPaths subDepth (top 159) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 159) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 7 8 11 13 16 17 18 19 23 25 28 32 34 40 42 46 50 53 56 60 65 69 73
  75 77 81 86 91 92 95 98 101 104 105 107 108 109 112 114 116 119 121 125 126
  127 130 131 132 134 136 141 144 148 149 152 155 158 162 165 167 168 169 172
  173 174 176 177 178 182 185 186 187 190 192 194 196 200 201 202 205 207 209
  211 216 218 220 224 227 228 229 232 233 236 240 244 245 248 251 254 257 261
  265 270 272 274 278 280 284 287 288 289 292 294 296 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 159) :=
  covered_of_runs_from hV (top_valid 159) paths_eq (by decide) (by decide)
    (fun i hi => a118 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part159
