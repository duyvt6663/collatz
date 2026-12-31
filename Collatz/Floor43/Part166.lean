import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 166 of 290 (202 runs). -/

namespace Collatz.Floor43.Part166

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  86, 342, 182, 438, 118, 374, 502, 14, 270, 142, 398, 206, 462, 46, 174, 430, 62, 318, 126, 254,
  510, 17, 273, 145, 401, 81, 337, 209, 465, 49, 305, 113, 241, 497, 9, 265, 329, 201, 457, 41,
  297, 169, 425, 105, 361, 233, 489, 25, 281, 153, 409, 89, 345, 217, 473, 57, 313, 185, 441, 121,
  377, 249, 13, 269, 141, 397, 77, 333, 205, 461, 45, 173, 429, 237, 493, 61, 317, 125, 253, 509,
  71, 327, 455, 39, 295, 167, 423, 103, 359, 23, 151, 407, 215, 471, 15, 271, 399, 79, 335, 239,
  495]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  414, 404, 0, 0, 239, 248, 241, 260, 0, 0, 415, 420, 644, 0, 621, 413, 418, 0, 414, 0, 430, 804,
  811, 0, 0, 614, 623, 645, 0, 659, 444, 420, 0, 445, 422, 0, 0, 601, 624, 432, 0, 423, 0, 614,
  615, 430, 0, 417, 427, 427, 0, 0, 253, 265, 0, 423, 425, 636, 596, 0, 0, 435, 417, 619, 630, 0,
  0, 407, 428, 245, 0, 277, 423, 408, 0, 0, 783, 791, 604, 0, 622, 607, 616, 0, 0, 409, 411, 453,
  0, 423, 250, 271, 0, 408, 405, 0, 630, 0, 648, 420, 408, 0, 0, 238, 239, 420, 0, 416, 409, 413,
  0, 0, 416, 426, 620, 0, 621, 637, 630, 0, 0, 811, 768, 426, 0, 420, 615, 615, 0, 0, 415, 414,
  242, 0, 235, 611, 610, 0, 0, 432, 436, 822, 0, 809, 610, 606, 0, 0, 642, 612, 410, 0, 429, 807,
  805, 0, 0, 601, 642, 966, 0, 985, 768, 792, 0, 0, 615, 607, 418, 0, 425, 601, 635, 0, 0, 785,
  780, 414, 0, 428, 609, 651, 0, 0, 406, 405, 768, 0, 779, 633, 657, 0, 0, 615, 612, 424, 0, 431,
  243, 250, 0, 0, 409, 430, 423, 0, 414, 634, 607, 0, 0, 423, 424, 613, 600, 0, 0, 424, 420, 0,
  287, 244, 424, 0, 411, 417, 0, 403, 241, 241, 0, 437, 421, 0, 635, 0, 613, 436, 434, 0, 663, 610,
  0, 0, 433, 432, 420, 406, 0, 0, 637, 614, 436, 0, 409, 620, 628, 0, 0, 807, 830, 450, 0, 438,
  636, 634, 0, 428, 429, 0, 620, 0, 616, 414, 407, 0, 231, 262, 0, 0, 401, 411, 0, 645, 611, 429,
  0, 441, 0, 427, 415, 244, 0, 248, 424, 419, 0, 254, 236, 0, 0, 417, 399]

theorem paths_eq : openPaths subDepth (top 166) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 166) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 12 14 16 20 21 22 25 26 27 29 31 34 38 41 44 47 49 55 57 58 62 64
  68 72 76 77 78 80 81 82 86 89 93 96 98 100 105 108 112 114 116 117 118 121
  122 123 126 127 131 135 136 140 141 143 144 145 148 149 152 153 154 157 158
  159 161 162 163 166 167 170 172 175 176 177 180 181 185 186 188 189 190 193
  194 197 202 204 207 208 212 214 218 222 225 229 234 236 238 241 245 247 251
  254 256 259 260 261 264 265 268 272 274 280 283 284 287 290 294 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 166) :=
  covered_of_runs_from hV (top_valid 166) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part166
