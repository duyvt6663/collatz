import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 216 of 290 (202 runs). -/

namespace Collatz.Floor43.Part216

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 388, 68, 324, 228, 484, 12, 140, 396, 204, 460, 28, 284, 156, 412, 92, 348, 60, 316, 444,
  37, 293, 421, 101, 357, 341, 213, 469, 53, 309, 181, 437, 245, 501, 285, 157, 413, 221, 477, 125,
  381, 11, 139, 395, 203, 459, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 443, 123, 379, 7,
  263, 135, 71, 327, 199, 455, 39, 295, 167, 423, 103, 359, 231, 487, 151, 407, 87, 343, 215, 55,
  311, 183, 439, 119, 375, 247, 503, 31, 287, 159, 415, 95, 351, 223, 479, 191, 447, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 608, 604, 400, 0, 412, 0, 438, 427, 241, 0, 245, 425, 467, 0, 245, 259, 0, 0, 435, 421, 416,
  426, 0, 624, 0, 603, 423, 425, 0, 250, 271, 0, 0, 406, 411, 0, 601, 608, 430, 0, 414, 605, 623,
  0, 0, 786, 799, 433, 0, 413, 640, 621, 0, 617, 635, 0, 0, 427, 410, 439, 405, 0, 0, 647, 632,
  419, 0, 430, 0, 427, 424, 273, 0, 247, 432, 419, 0, 423, 0, 430, 429, 420, 0, 0, 630, 614, 606,
  0, 652, 790, 810, 0, 0, 448, 418, 627, 0, 615, 628, 0, 618, 415, 421, 0, 428, 406, 0, 0, 413,
  408, 605, 0, 612, 408, 0, 419, 248, 241, 0, 240, 0, 244, 436, 418, 0, 420, 0, 427, 0, 606, 617,
  411, 0, 421, 272, 0, 236, 453, 409, 0, 611, 627, 0, 0, 411, 424, 619, 0, 596, 821, 814, 0, 0,
  421, 438, 632, 0, 649, 423, 420, 0, 0, 258, 237, 609, 0, 599, 421, 423, 0, 417, 0, 414, 253, 259,
  0, 0, 432, 422, 0, 413, 414, 604, 0, 608, 425, 402, 0, 606, 0, 630, 820, 806, 0, 0, 423, 422,
  619, 0, 608, 603, 634, 0, 0, 431, 411, 604, 0, 617, 781, 851, 0, 0, 1015, 961, 782, 0, 836, 646,
  623, 0, 0, 767, 791, 0, 410, 406, 241, 0, 247, 406, 420, 0, 0, 610, 620, 418, 0, 412, 0, 409,
  419, 628, 0, 627, 812, 792, 0, 0, 617, 626, 624, 0, 601, 429, 430, 0, 0, 246, 257, 426, 0, 412,
  0, 246, 257, 427, 0, 420, 426, 419, 0, 0, 601, 658, 611, 0, 615, 428, 454, 0, 0, 619, 608, 791,
  0, 808, 238, 0, 257, 432, 413, 0, 0, 622, 620, 423, 0, 426, 0, 432, 408]

theorem paths_eq : openPaths subDepth (top 216) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 216) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 8 12 16 21 24 26 28 34 37 38 41 43 46 47 48 51 52 54 55 59 61 65 68
  71 75 78 81 85 86 87 89 90 91 94 96 98 99 101 103 106 110 113 116 122 126
  130 131 134 138 141 142 146 149 150 151 154 156 158 160 165 167 169 173 178
  181 183 185 187 191 192 193 196 198 200 201 202 206 209 210 211 214 215 216
  218 219 220 223 224 226 230 235 236 239 242 245 246 247 250 251 252 254 256
  261 266 270 274 275 276 278 280 284 285 287 290 295 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 216) :=
  covered_of_runs_from hV (top_valid 216) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part216
