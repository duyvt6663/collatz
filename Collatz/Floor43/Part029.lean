import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 29 of 290 (202 runs). -/

namespace Collatz.Floor43.Part029

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 392, 72, 328, 40, 296, 168, 424, 104, 360, 232, 488, 152, 408, 88, 344, 472, 4, 260, 132,
  388, 68, 324, 196, 452, 36, 292, 164, 100, 356, 20, 276, 148, 404, 84, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 140, 396, 76, 332, 460, 44, 300, 172, 428, 108, 364, 236, 492, 2, 258,
  130, 386, 194, 450, 290, 162, 418, 50, 306, 370, 242, 498, 74, 330, 170, 426, 106, 362, 234, 17,
  273, 337, 209, 465, 177, 433, 9, 265, 393, 41, 297, 105, 361, 233, 489, 153, 409, 89, 345, 473]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  644, 624, 0, 0, 422, 404, 429, 414, 0, 0, 237, 261, 424, 0, 440, 411, 0, 405, 625, 606, 0, 0,
  429, 423, 248, 0, 253, 624, 613, 0, 0, 816, 790, 407, 0, 422, 597, 629, 0, 260, 260, 0, 0, 422,
  417, 670, 0, 625, 414, 418, 0, 422, 0, 424, 432, 0, 399, 626, 621, 0, 0, 823, 789, 628, 0, 632,
  629, 620, 0, 0, 424, 409, 262, 0, 252, 417, 426, 0, 0, 439, 440, 608, 0, 613, 408, 421, 0, 439,
  0, 447, 240, 241, 0, 611, 617, 0, 0, 778, 774, 421, 0, 421, 645, 606, 0, 0, 454, 409, 610, 655,
  0, 0, 414, 413, 965, 0, 995, 785, 803, 0, 0, 607, 627, 797, 0, 804, 617, 630, 0, 0, 786, 803,
  421, 0, 427, 605, 605, 0, 265, 277, 0, 0, 422, 407, 619, 0, 613, 415, 419, 0, 417, 0, 453, 631,
  629, 0, 0, 412, 418, 635, 0, 634, 795, 781, 0, 0, 427, 415, 606, 0, 620, 402, 416, 0, 0, 246,
  248, 622, 599, 0, 0, 810, 801, 429, 0, 426, 633, 634, 0, 620, 629, 0, 0, 412, 426, 412, 408, 0,
  0, 417, 423, 624, 0, 610, 255, 270, 0, 0, 416, 417, 415, 0, 409, 437, 434, 0, 0, 601, 612, 250,
  245, 0, 0, 446, 426, 408, 424, 0, 0, 246, 244, 415, 0, 418, 607, 616, 0, 0, 423, 438, 249, 253,
  0, 0, 406, 421, 422, 0, 419, 400, 409, 0, 0, 614, 617, 0, 260, 241, 404, 0, 427, 0, 639, 629,
  425, 0, 415, 0, 412, 416, 436, 424, 0, 0, 614, 623, 0, 616, 603, 794, 0, 819, 442, 415, 0, 0,
  631, 653, 0, 259, 258, 444, 0, 416, 657, 630, 0, 0, 427, 415, 419, 418, 0]

theorem paths_eq : openPaths subDepth (top 29) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 29) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 7 12 15 18 19 23 27 28 31 32 33 36 37 43 45 47 49 53 56 58 61 62 63
  65 66 67 71 75 79 81 83 85 89 93 94 97 98 99 102 103 107 109 113 114 116
  117 118 121 122 123 125 126 127 130 131 132 135 136 142 144 146 148 152 154
  158 161 162 163 166 168 170 172 177 178 181 182 183 186 187 189 190 194 196
  200 203 208 210 213 217 218 223 225 230 234 235 239 244 246 249 253 254 258
  262 263 266 269 271 275 277 278 279 281 282 286 287 290 294 295 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 29) :=
  covered_of_runs_from hV (top_valid 29) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part029
