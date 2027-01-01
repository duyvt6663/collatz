import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 9 of 290 (202 runs). -/

namespace Collatz.Floor43.Part009

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 32, 160, 416, 224, 480, 40, 296, 168, 104, 360, 88, 216, 472, 56, 312, 184, 440, 248,
  504, 1, 257, 65, 193, 449, 145, 401, 81, 337, 209, 465, 113, 369, 497, 25, 281, 57, 313, 441,
  121, 377, 3, 259, 131, 387, 67, 323, 195, 451, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147,
  403, 83, 339, 211, 467, 51, 307, 371, 243, 499, 27, 283, 155, 91, 347, 59, 315, 187, 443, 123,
  379, 251, 507, 39, 295, 167, 103, 359, 23, 279, 87, 215, 471, 55, 311, 183, 439, 119, 375, 247,
  503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 448, 426, 253, 0, 247, 0, 419, 419, 595, 596, 0, 0, 407, 410, 0, 242, 263, 415, 0, 422, 413,
  413, 0, 0, 648, 609, 415, 0, 407, 0, 399, 428, 258, 0, 242, 423, 418, 0, 605, 0, 621, 418, 406,
  0, 0, 790, 784, 613, 0, 624, 660, 632, 0, 0, 413, 437, 0, 426, 422, 616, 0, 610, 431, 418, 0, 0,
  270, 251, 0, 444, 409, 595, 614, 0, 0, 455, 407, 423, 419, 0, 0, 604, 617, 621, 0, 615, 410, 411,
  0, 0, 621, 609, 796, 0, 798, 0, 605, 615, 426, 0, 469, 0, 420, 417, 438, 402, 0, 0, 251, 246,
  639, 0, 631, 426, 400, 0, 426, 0, 439, 251, 254, 0, 0, 418, 413, 789, 0, 783, 977, 971, 0, 0,
  779, 794, 624, 0, 645, 804, 785, 0, 0, 623, 645, 619, 0, 607, 418, 409, 0, 430, 0, 412, 412, 432,
  0, 0, 624, 621, 620, 0, 635, 428, 418, 0, 0, 629, 597, 805, 0, 783, 467, 410, 0, 0, 624, 609,
  424, 0, 404, 246, 249, 0, 0, 607, 623, 782, 0, 806, 415, 421, 0, 0, 626, 595, 237, 0, 261, 424,
  419, 0, 0, 413, 412, 404, 0, 419, 610, 605, 0, 420, 0, 430, 624, 607, 0, 0, 417, 424, 402, 448,
  0, 0, 241, 238, 0, 645, 613, 412, 0, 416, 247, 244, 0, 0, 412, 434, 798, 0, 799, 602, 629, 0, 0,
  621, 636, 418, 0, 411, 410, 0, 409, 607, 614, 0, 0, 430, 408, 433, 417, 0, 0, 260, 248, 0, 405,
  410, 246, 0, 246, 436, 0, 421, 0, 618, 617, 417, 0, 420, 807, 776, 0, 0, 644, 621, 602, 0, 607,
  407, 429, 0, 0, 250, 263, 430, 0, 444, 428, 433, 0, 0, 611, 619]

theorem paths_eq : openPaths subDepth (top 9) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 9) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 18 21 25 26 29 32 36 39 41 43 46 47 48 50 51 52 56 59 62 64 70
  72 73 77 79 83 84 86 88 92 93 95 97 98 101 104 106 111 113 115 119 124 126
  128 129 130 133 134 135 137 138 139 142 143 144 146 148 152 154 158 159 161
  163 167 168 170 171 175 176 179 184 185 186 188 189 193 194 198 202 204 207
  208 212 214 218 220 226 227 230 235 237 239 240 241 244 245 248 251 253 257
  259 265 269 274 275 278 279 280 283 284 285 287 289 294 297 301 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 9) :=
  covered_of_runs_from hV (top_valid 9) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part009
