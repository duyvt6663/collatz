import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 83 of 290 (202 runs). -/

namespace Collatz.Floor43.Part083

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  272, 144, 400, 208, 464, 48, 304, 176, 432, 112, 368, 240, 496, 8, 264, 136, 392, 72, 328, 200,
  456, 168, 424, 104, 360, 488, 24, 280, 408, 88, 344, 216, 472, 56, 312, 184, 440, 120, 376, 248,
  504, 140, 396, 76, 332, 204, 44, 300, 172, 428, 108, 364, 236, 492, 284, 156, 412, 220, 476, 6,
  262, 70, 326, 198, 454, 102, 230, 486, 54, 310, 182, 118, 374, 142, 398, 46, 174, 430, 238, 494,
  21, 277, 149, 85, 341, 245, 501, 77, 333, 205, 45, 301, 173, 429, 109, 365, 285, 157, 413, 221,
  477]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  418, 411, 0, 0, 428, 438, 617, 0, 621, 445, 0, 413, 246, 247, 0, 0, 428, 429, 234, 0, 253, 611,
  622, 0, 0, 441, 424, 424, 0, 433, 641, 630, 0, 0, 779, 807, 609, 0, 617, 252, 263, 0, 0, 396,
  406, 411, 0, 417, 627, 633, 0, 0, 623, 611, 412, 0, 426, 599, 619, 0, 0, 799, 789, 0, 256, 241,
  427, 0, 421, 610, 612, 0, 0, 429, 411, 425, 407, 0, 0, 650, 599, 410, 0, 416, 0, 413, 411, 773,
  0, 774, 621, 625, 0, 0, 625, 601, 420, 0, 424, 406, 433, 0, 0, 663, 607, 794, 0, 822, 621, 611,
  0, 0, 787, 785, 999, 0, 1032, 798, 786, 0, 0, 610, 620, 405, 422, 0, 0, 249, 248, 418, 0, 444,
  639, 604, 0, 0, 407, 421, 413, 437, 0, 0, 640, 612, 775, 0, 769, 660, 613, 0, 0, 609, 617, 428,
  0, 416, 261, 255, 0, 0, 433, 418, 423, 410, 0, 0, 429, 403, 632, 0, 619, 414, 0, 420, 241, 241,
  0, 0, 602, 620, 425, 0, 426, 859, 0, 788, 619, 628, 0, 0, 629, 621, 428, 0, 430, 0, 414, 408,
  613, 635, 0, 0, 449, 416, 0, 409, 442, 627, 0, 627, 415, 411, 0, 438, 0, 444, 254, 232, 0, 409,
  0, 435, 244, 236, 0, 418, 0, 427, 0, 623, 645, 416, 0, 419, 258, 0, 262, 417, 405, 0, 0, 424,
  424, 620, 0, 609, 450, 407, 0, 434, 0, 438, 261, 239, 0, 423, 424, 0, 0, 266, 248, 450, 424, 0,
  0, 631, 617, 420, 0, 411, 0, 429, 429, 604, 0, 605, 796, 800, 0, 0, 621, 654, 611, 0, 596, 428,
  406, 0, 0, 437, 403, 423, 0, 425, 601, 616, 0, 414, 431, 0, 0, 248, 256]

theorem paths_eq : openPaths subDepth (top 83) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 83) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 11 16 20 22 26 29 31 34 35 36 38 43 45 48 49 52 53 56 58 61 62 65
  69 70 74 76 80 83 86 87 89 90 91 94 95 98 100 104 105 107 108 109 112 113
  114 116 117 118 121 122 124 129 132 133 137 139 143 144 146 147 148 151 152
  155 160 162 166 168 170 173 178 179 182 183 185 186 187 190 191 194 197 199
  203 206 209 211 215 219 223 229 230 233 237 241 243 245 247 251 255 260 265
  266 269 272 275 276 277 280 281 282 284 286 290 293 295 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 83) :=
  covered_of_runs_from hV (top_valid 83) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part083
