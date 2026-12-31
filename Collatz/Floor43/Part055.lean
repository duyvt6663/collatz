import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 55 of 290 (202 runs). -/

namespace Collatz.Floor43.Part055

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  38, 294, 102, 230, 486, 22, 150, 406, 182, 438, 118, 374, 246, 502, 158, 414, 94, 350, 478, 62,
  318, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 417, 97, 353, 225, 17, 273, 145, 401, 81,
  337, 209, 465, 305, 177, 433, 241, 497, 25, 281, 89, 217, 473, 57, 313, 185, 441, 121, 377, 249,
  505, 37, 293, 101, 229, 485, 21, 149, 405, 213, 469, 53, 309, 181, 437, 117, 373, 245, 501, 215,
  471, 55, 311, 375, 247, 503, 15, 271, 143, 399, 79, 335, 47, 303, 431, 191, 447, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  426, 0, 424, 238, 267, 0, 406, 414, 0, 619, 0, 634, 416, 401, 0, 0, 411, 413, 676, 636, 0, 0,
  425, 408, 406, 0, 411, 609, 601, 0, 0, 603, 596, 417, 0, 424, 645, 622, 0, 0, 778, 817, 242, 0,
  245, 415, 430, 0, 0, 623, 624, 406, 0, 429, 0, 436, 418, 409, 0, 425, 254, 238, 0, 0, 784, 773,
  637, 0, 616, 645, 629, 0, 0, 419, 441, 780, 0, 821, 610, 610, 0, 0, 982, 976, 785, 0, 793, 636,
  607, 0, 0, 425, 420, 606, 0, 616, 792, 786, 0, 0, 424, 426, 620, 0, 633, 408, 417, 0, 619, 0,
  627, 805, 838, 0, 0, 424, 403, 633, 0, 601, 431, 421, 0, 0, 248, 252, 635, 0, 619, 419, 403, 0,
  406, 0, 411, 414, 431, 0, 0, 625, 605, 0, 406, 410, 248, 0, 250, 0, 437, 397, 261, 0, 264, 402,
  0, 415, 0, 628, 626, 425, 0, 407, 800, 771, 0, 0, 604, 596, 625, 0, 622, 401, 405, 0, 0, 241,
  245, 444, 0, 426, 442, 424, 0, 0, 601, 630, 0, 426, 428, 291, 0, 256, 416, 0, 428, 0, 626, 630,
  419, 0, 427, 444, 411, 0, 603, 0, 622, 410, 414, 0, 259, 240, 0, 0, 435, 414, 270, 0, 240, 412,
  427, 0, 0, 437, 422, 636, 0, 598, 623, 622, 0, 0, 409, 425, 626, 0, 637, 801, 802, 0, 258, 0,
  241, 432, 422, 0, 0, 245, 262, 415, 0, 419, 426, 434, 0, 0, 429, 427, 620, 0, 660, 614, 615, 0,
  0, 441, 452, 606, 0, 633, 796, 801, 0, 0, 423, 415, 648, 0, 622, 621, 0, 616, 423, 404, 0, 404,
  0, 424, 256, 0, 246, 415, 420, 0, 0, 618, 615, 454, 0, 423, 0, 435, 414]

theorem paths_eq : openPaths subDepth (top 55) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 55) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 17 19 23 26 28 31 32 35 37 40 41 44 49 50 53 56 59 64 65 66 68
  69 70 74 75 77 78 79 82 83 84 86 87 88 92 95 96 97 100 102 104 106 110 111
  112 115 117 119 121 126 128 130 134 136 140 143 148 152 157 158 161 162 163
  166 167 168 170 172 177 180 184 185 188 192 196 197 200 202 206 208 214 218
  223 225 227 228 229 233 236 237 238 242 247 251 253 257 260 261 262 266 269
  270 271 274 276 278 279 281 283 287 291 295 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 55) :=
  covered_of_runs_from hV (top_valid 55) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part055
