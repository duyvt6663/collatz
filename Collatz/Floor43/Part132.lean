import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 132 of 290 (174 runs). -/

namespace Collatz.Floor43.Part132

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 68, 196, 452, 164, 420, 140, 396, 76, 332, 204, 28, 284, 92, 348, 220, 476, 124, 252,
  508, 2, 258, 130, 386, 66, 322, 194, 450, 162, 418, 98, 354, 226, 306, 178, 434, 242, 498, 6,
  262, 134, 390, 70, 326, 198, 454, 294, 166, 422, 230, 486, 214, 470, 54, 310, 374, 246, 502, 14,
  270, 142, 398, 78, 334, 206, 462, 46, 302, 430, 110, 366, 238, 494, 30, 286, 158, 414, 94, 350,
  222, 478, 190, 446, 126, 382, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  420, 452, 0, 0, 247, 244, 0, 420, 425, 615, 624, 0, 0, 424, 416, 0, 425, 429, 237, 0, 245, 0,
  420, 412, 247, 0, 253, 416, 425, 0, 0, 605, 608, 416, 0, 410, 610, 640, 0, 0, 423, 432, 0, 794,
  780, 634, 0, 633, 605, 610, 0, 0, 448, 422, 445, 403, 0, 621, 0, 632, 416, 434, 0, 0, 423, 404,
  241, 0, 270, 597, 614, 0, 0, 415, 413, 416, 0, 436, 620, 629, 0, 0, 795, 783, 624, 0, 647, 403,
  0, 432, 245, 247, 0, 0, 418, 414, 657, 0, 655, 417, 421, 0, 425, 0, 415, 412, 446, 0, 0, 665,
  599, 0, 434, 439, 243, 0, 251, 630, 0, 615, 799, 797, 0, 0, 409, 425, 598, 0, 615, 423, 422, 0,
  0, 256, 261, 617, 0, 596, 422, 421, 0, 412, 0, 439, 415, 441, 0, 0, 618, 596, 0, 400, 422, 259,
  0, 257, 270, 261, 0, 0, 411, 436, 260, 0, 262, 463, 416, 0, 0, 412, 406, 423, 0, 423, 606, 640,
  0, 0, 654, 616, 783, 0, 793, 827, 796, 0, 0, 983, 961, 422, 0, 420, 604, 630, 0, 0, 787, 791,
  632, 0, 605, 610, 614, 0, 0, 427, 415, 427, 430, 0, 0, 817, 798, 646, 0, 641, 598, 630, 0, 0,
  413, 405, 236, 0, 244, 424, 415, 0, 0, 424, 428, 630, 0, 621, 624, 613, 0, 0, 409, 429, 641, 0,
  626, 788, 778, 0, 245, 259, 0, 0, 427, 425, 616, 0, 596, 419, 428, 0, 420, 0, 436]

theorem paths_eq : openPaths subDepth (top 132) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 132) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 17 22 26 31 32 35 37 41 43 44 45 47 48 49 53 55 59 61 65 69 70
  74 77 79 82 83 84 86 89 94 96 98 100 104 106 110 113 117 119 120 121 124
  126 128 130 135 137 139 143 145 149 152 156 161 165 169 171 174 175 178 179
  180 182 183 184 187 188 189 192 193 196 197 198 200 201 202 206 208 211 212
  213 215 216 217 221 225 229 231 233 234 235 239 242 243 244 247 252 254 256
  260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 132) :=
  covered_of_runs_from hV (top_valid 132) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part132
