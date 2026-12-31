import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 22 of 290 (202 runs). -/

namespace Collatz.Floor43.Part022

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 68, 196, 452, 164, 420, 140, 396, 76, 332, 204, 28, 284, 92, 348, 220, 476, 124, 252,
  508, 2, 258, 130, 386, 66, 322, 194, 450, 162, 418, 98, 354, 226, 306, 178, 434, 242, 498, 6,
  262, 134, 390, 70, 326, 198, 454, 294, 166, 422, 230, 486, 14, 270, 142, 398, 78, 334, 206, 462,
  46, 302, 430, 110, 366, 238, 494, 30, 286, 158, 414, 94, 350, 222, 478, 190, 446, 126, 382, 510,
  131, 387, 67, 323, 195, 451, 99, 355, 227, 307, 179, 435, 243, 499, 11, 267, 43, 299, 171, 107,
  363]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 414, 458, 246, 0, 249, 408, 0, 417, 0, 631, 612, 425, 0, 411, 424, 0, 430, 253, 243, 0, 426,
  0, 407, 274, 244, 0, 0, 449, 424, 635, 0, 619, 422, 434, 0, 0, 622, 704, 416, 0, 413, 816, 0,
  784, 606, 630, 0, 0, 606, 617, 417, 0, 425, 0, 418, 437, 642, 602, 0, 0, 412, 424, 427, 0, 412,
  242, 257, 0, 0, 615, 601, 418, 0, 418, 432, 417, 0, 0, 644, 617, 808, 0, 815, 619, 615, 0, 445,
  424, 0, 0, 247, 255, 426, 0, 407, 603, 619, 0, 0, 412, 430, 414, 410, 0, 0, 443, 415, 602, 0,
  606, 423, 0, 404, 256, 232, 0, 633, 607, 0, 0, 782, 791, 429, 0, 416, 618, 618, 0, 0, 409, 423,
  249, 0, 233, 607, 594, 0, 0, 417, 421, 424, 427, 0, 0, 432, 416, 615, 0, 630, 440, 0, 414, 257,
  237, 0, 629, 0, 635, 781, 782, 0, 0, 802, 803, 974, 0, 979, 426, 447, 0, 0, 611, 607, 772, 0,
  802, 618, 614, 0, 0, 624, 621, 415, 0, 407, 0, 430, 429, 805, 0, 813, 620, 605, 0, 0, 617, 632,
  416, 0, 420, 245, 268, 0, 0, 402, 433, 416, 0, 418, 606, 595, 0, 0, 612, 658, 434, 0, 413, 645,
  634, 0, 0, 837, 807, 0, 250, 246, 410, 0, 420, 646, 656, 0, 0, 409, 431, 419, 415, 0, 605, 0,
  629, 417, 421, 0, 0, 400, 428, 626, 0, 618, 827, 792, 0, 0, 636, 635, 418, 429, 0, 0, 618, 619,
  430, 0, 396, 0, 421, 419, 427, 0, 428, 627, 624, 0, 410, 420, 0, 0, 241, 244, 242, 0, 250, 423,
  411, 0, 0, 428, 426, 612, 0, 622, 418, 418, 0, 423, 0, 423, 246, 255, 0]

theorem paths_eq : openPaths subDepth (top 22) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 22) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 17 21 25 30 32 34 38 41 42 44 45 46 49 50 53 56 58 62 65 70
  71 74 76 80 81 83 84 85 88 93 96 97 101 103 107 110 113 117 118 121 122 123
  126 127 131 135 136 140 142 146 149 152 156 158 159 160 163 164 165 167 168
  172 173 174 176 177 178 181 182 185 188 189 191 192 193 196 197 200 205 207
  210 211 214 215 218 220 223 224 227 231 232 236 238 242 244 248 251 252 253
  256 257 259 263 266 269 272 274 277 284 289 291 293 295 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 22) :=
  covered_of_runs_from hV (top_valid 22) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part022
