import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 183 of 290 (202 runs). -/

namespace Collatz.Floor43.Part183

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  134, 390, 70, 326, 198, 38, 294, 14, 270, 334, 206, 462, 158, 414, 94, 350, 222, 478, 126, 382,
  254, 1, 257, 321, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 9, 265, 137, 393, 73, 329, 457,
  41, 297, 169, 425, 105, 361, 233, 489, 25, 153, 409, 217, 473, 57, 313, 185, 441, 121, 377, 249,
  505, 13, 269, 333, 205, 461, 29, 285, 157, 413, 93, 349, 221, 477, 189, 445, 125, 381, 253, 167,
  423, 103, 359, 231, 23, 279, 151, 55, 311, 119, 375, 247, 503, 31, 287, 95, 223, 479, 191, 447]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  420, 427, 0, 0, 257, 244, 412, 0, 436, 623, 619, 0, 0, 419, 413, 241, 238, 0, 0, 417, 413, 247,
  258, 0, 0, 413, 408, 409, 0, 429, 420, 418, 0, 0, 624, 611, 604, 633, 0, 0, 430, 447, 406, 0,
  415, 606, 628, 0, 0, 805, 786, 619, 0, 625, 0, 415, 420, 604, 0, 640, 431, 437, 0, 261, 0, 242,
  416, 424, 0, 0, 415, 414, 426, 0, 413, 618, 605, 0, 0, 618, 611, 784, 0, 805, 452, 449, 0, 0,
  636, 614, 426, 0, 417, 237, 268, 0, 0, 625, 628, 411, 0, 412, 0, 457, 422, 668, 0, 617, 796, 773,
  0, 0, 624, 640, 608, 0, 599, 418, 429, 0, 431, 0, 413, 607, 614, 0, 0, 792, 792, 812, 0, 787,
  960, 992, 0, 0, 433, 416, 609, 0, 616, 781, 809, 0, 0, 643, 603, 415, 0, 411, 0, 683, 628, 411,
  0, 426, 253, 0, 280, 429, 412, 0, 0, 246, 263, 431, 0, 411, 454, 422, 0, 0, 602, 640, 594, 0,
  626, 431, 414, 0, 0, 648, 632, 791, 0, 788, 236, 0, 249, 420, 421, 0, 0, 424, 415, 417, 0, 438,
  629, 615, 0, 428, 448, 0, 0, 251, 248, 605, 0, 630, 394, 408, 0, 0, 426, 407, 610, 0, 604, 785,
  797, 0, 0, 609, 629, 0, 410, 409, 257, 0, 245, 428, 413, 0, 0, 648, 619, 441, 0, 414, 418, 438,
  0, 0, 266, 255, 410, 0, 412, 626, 648, 0, 0, 405, 418, 419, 441, 0, 0, 609, 636, 413, 0, 418,
  604, 0, 634, 420, 418, 0, 786, 806, 0, 0, 621, 658, 619, 0, 632, 425, 405, 0, 408, 0, 406, 263,
  254, 0, 422, 460, 0, 603, 0, 632, 408, 404, 0, 417, 404, 0, 0, 271, 237]

theorem paths_eq : openPaths subDepth (top 183) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 183) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 19 22 27 30 34 35 36 37 41 44 46 49 50 51 53 56 59 61 66 70 72
  75 76 79 80 81 83 84 88 89 92 97 98 101 104 107 108 109 112 113 114 116 118
  122 124 127 128 129 131 132 133 136 138 140 141 142 145 146 149 152 155 159
  164 168 172 173 174 176 178 182 183 185 188 193 195 198 199 202 207 209 211
  215 218 219 220 223 224 227 231 235 236 239 241 246 249 250 254 256 260 263
  266 268 270 271 274 275 276 278 280 284 288 291 293 295 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 183) :=
  covered_of_runs_from hV (top_valid 183) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part183
