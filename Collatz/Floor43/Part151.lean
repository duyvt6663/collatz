import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 151 of 290 (202 runs). -/

namespace Collatz.Floor43.Part151

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 64, 320, 224, 480, 264, 136, 392, 200, 456, 24, 280, 152, 408, 88, 344, 56, 312,
  184, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 354, 226, 482, 10, 266, 138, 394, 74, 330,
  202, 458, 42, 298, 170, 426, 106, 362, 490, 26, 282, 154, 410, 90, 346, 218, 474, 58, 186, 442,
  250, 506, 46, 302, 366, 238, 494, 286, 158, 414, 222, 478, 62, 318, 190, 446, 126, 382, 254, 510,
  71, 327, 167, 423, 103, 359, 231, 47, 303, 367, 239, 495, 287, 159, 415, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 428, 416, 630, 0, 624, 456, 421, 0, 413, 0, 416, 247, 231, 0, 417, 422, 0, 0, 232, 238, 0,
  413, 418, 412, 0, 410, 604, 600, 0, 427, 417, 0, 0, 242, 244, 0, 407, 431, 643, 0, 634, 810, 811,
  0, 0, 632, 611, 672, 0, 630, 446, 439, 0, 424, 413, 0, 0, 613, 621, 423, 0, 412, 413, 459, 0, 0,
  620, 609, 433, 0, 415, 251, 261, 0, 0, 608, 634, 838, 0, 781, 471, 412, 0, 0, 636, 611, 240, 0,
  247, 414, 419, 0, 0, 428, 465, 423, 0, 417, 641, 618, 0, 632, 0, 625, 785, 795, 0, 0, 413, 412,
  619, 0, 603, 618, 614, 0, 0, 778, 796, 783, 0, 786, 976, 980, 0, 0, 421, 436, 644, 0, 611, 799,
  785, 0, 0, 616, 611, 612, 0, 619, 417, 407, 0, 409, 0, 426, 790, 785, 0, 0, 632, 619, 597, 0,
  626, 403, 410, 0, 0, 253, 251, 419, 0, 426, 431, 421, 0, 0, 600, 612, 418, 0, 417, 0, 632, 606,
  424, 0, 411, 243, 0, 283, 414, 418, 0, 258, 0, 254, 409, 405, 0, 0, 420, 425, 442, 0, 417, 617,
  621, 0, 424, 0, 423, 433, 466, 0, 0, 621, 602, 0, 422, 407, 257, 0, 266, 406, 412, 0, 0, 242,
  258, 647, 0, 614, 411, 423, 0, 0, 418, 437, 615, 0, 600, 795, 788, 0, 0, 635, 623, 256, 249, 0,
  0, 415, 416, 415, 409, 0, 0, 245, 238, 469, 0, 441, 632, 634, 0, 0, 451, 407, 240, 252, 0, 0,
  430, 428, 424, 0, 419, 420, 416, 0, 0, 627, 615, 406, 443, 0, 0, 434, 406, 637, 0, 613, 636, 602,
  0, 0, 429, 417, 430, 0, 405, 598, 612, 0, 0, 782, 782, 606, 0, 634]

theorem paths_eq : openPaths subDepth (top 151) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 151) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 11 15 20 24 27 28 31 37 39 41 42 43 46 47 48 50 52 55 59 62 64 68
  71 76 77 78 80 81 85 86 90 94 96 99 100 102 104 105 106 109 111 113 114 115
  118 119 120 122 123 124 127 129 131 132 133 136 137 138 140 142 146 147 148
  151 152 153 155 157 162 165 169 170 173 176 179 183 188 193 195 198 199 203
  205 209 212 216 221 224 226 230 233 234 235 238 239 244 246 251 255 256 260
  265 267 270 274 275 277 281 284 285 286 290 293 295 298 299 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 151) :=
  covered_of_runs_from hV (top_valid 151) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part151
