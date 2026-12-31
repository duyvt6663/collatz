import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 40 of 290 (202 runs). -/

namespace Collatz.Floor43.Part040

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 324, 196, 452, 164, 420, 140, 396, 76, 332, 460, 28, 284, 92, 348, 220, 476, 380, 252,
  508, 2, 258, 130, 386, 66, 322, 194, 450, 162, 418, 98, 354, 482, 50, 178, 434, 242, 498, 6, 262,
  134, 390, 70, 326, 198, 454, 38, 166, 422, 230, 486, 14, 270, 142, 398, 78, 334, 206, 462, 46,
  302, 174, 110, 366, 238, 494, 30, 286, 158, 414, 94, 350, 222, 478, 190, 446, 126, 382, 254, 131,
  387, 67, 323, 195, 451, 99, 355, 483, 51, 179, 435, 243, 499, 11, 267, 43, 299, 427, 107, 363]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  248, 245, 0, 0, 420, 419, 425, 0, 410, 436, 423, 0, 0, 595, 635, 0, 255, 244, 404, 0, 421, 0,
  246, 247, 421, 0, 426, 655, 628, 0, 0, 407, 428, 421, 428, 0, 412, 418, 0, 0, 607, 615, 0, 611,
  601, 797, 0, 783, 405, 419, 0, 0, 633, 609, 0, 418, 422, 414, 0, 403, 627, 607, 0, 0, 243, 238,
  412, 0, 431, 435, 416, 0, 0, 642, 608, 608, 0, 617, 432, 425, 0, 0, 624, 608, 779, 0, 782, 263,
  0, 269, 413, 428, 0, 0, 611, 639, 438, 0, 402, 0, 408, 438, 0, 405, 411, 615, 611, 0, 0, 417,
  425, 0, 246, 242, 420, 0, 415, 782, 0, 796, 620, 650, 0, 0, 612, 612, 415, 0, 420, 236, 235, 0,
  0, 416, 442, 409, 0, 424, 621, 598, 0, 0, 414, 417, 649, 641, 0, 0, 434, 413, 0, 251, 276, 416,
  0, 411, 0, 784, 795, 608, 0, 614, 969, 982, 0, 0, 817, 809, 605, 0, 627, 427, 424, 0, 0, 623,
  606, 855, 0, 792, 427, 408, 0, 0, 652, 631, 422, 0, 429, 0, 640, 626, 789, 0, 861, 411, 427, 0,
  0, 605, 594, 419, 0, 430, 252, 248, 0, 0, 605, 612, 412, 0, 453, 405, 430, 0, 0, 611, 643, 792,
  0, 785, 628, 654, 0, 444, 414, 0, 0, 239, 247, 415, 0, 445, 601, 623, 0, 0, 407, 412, 0, 433,
  421, 636, 0, 608, 619, 608, 0, 0, 419, 457, 626, 0, 639, 806, 777, 0, 614, 0, 627, 419, 408, 0,
  413, 0, 420, 417, 0, 415, 0, 643, 624, 409, 0, 437, 241, 0, 248, 413, 416, 0, 0, 429, 415, 240,
  0, 263, 599, 597, 0, 0, 434, 453, 408, 432, 0, 0, 252, 260, 413, 0, 411]

theorem paths_eq : openPaths subDepth (top 40) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 40) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 18 23 27 28 32 34 37 41 43 44 45 47 48 52 53 56 59 61 66 69 73
  74 75 77 79 83 84 86 89 94 95 98 101 104 106 110 114 117 119 120 121 124
  125 128 133 135 138 139 143 145 149 153 157 158 159 161 162 163 166 167 168
  170 172 176 177 179 180 184 185 188 191 192 194 195 199 200 203 208 209 212
  214 218 219 221 222 223 226 231 234 235 239 242 245 246 247 251 254 255 256
  258 260 262 266 269 272 275 279 283 287 289 293 295 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 40) :=
  covered_of_runs_from hV (top_valid 40) paths_eq (by decide) (by decide)
    (fun i hi => a118 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part040
