import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 74 of 290 (174 runs). -/

namespace Collatz.Floor43.Part074

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 97, 353, 225, 481, 17, 273, 145, 401, 81, 337,
  209, 465, 177, 433, 113, 369, 241, 201, 457, 41, 297, 105, 233, 489, 25, 153, 409, 217, 473, 57,
  313, 185, 441, 121, 377, 249, 505, 37, 165, 421, 229, 485, 149, 405, 85, 341, 469, 53, 309, 181,
  437, 117, 373, 245, 501, 151, 407, 311, 183, 439, 247, 503, 15, 271, 79, 335, 207, 463, 367, 239,
  495, 63, 319, 447, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 789, 787, 611, 0, 638, 959, 971, 0, 0, 798, 792, 607, 0, 611, 418, 420, 0, 0, 626, 613, 848,
  0, 817, 411, 429, 0, 0, 620, 632, 400, 0, 410, 0, 593, 636, 796, 0, 802, 416, 426, 0, 0, 601,
  630, 419, 0, 405, 248, 253, 0, 0, 620, 649, 399, 0, 430, 426, 414, 0, 0, 636, 629, 802, 0, 776,
  606, 621, 0, 419, 425, 0, 0, 263, 236, 423, 0, 436, 591, 633, 0, 0, 412, 428, 412, 439, 0, 0,
  245, 253, 419, 0, 417, 239, 242, 0, 437, 408, 0, 624, 0, 615, 409, 432, 0, 0, 403, 414, 600, 617,
  0, 0, 404, 410, 0, 247, 244, 422, 0, 417, 243, 234, 0, 0, 408, 461, 419, 0, 428, 613, 595, 0, 0,
  604, 611, 424, 0, 415, 626, 620, 0, 0, 792, 782, 0, 440, 424, 610, 605, 0, 0, 435, 409, 0, 244,
  241, 419, 0, 420, 259, 0, 252, 425, 411, 0, 0, 631, 618, 415, 0, 414, 0, 411, 426, 608, 0, 609,
  424, 425, 0, 0, 617, 601, 821, 0, 820, 422, 422, 0, 0, 615, 622, 424, 0, 451, 245, 262, 0, 0,
  234, 252, 426, 0, 443, 415, 0, 406, 425, 421, 0, 0, 615, 622, 0, 428, 411, 262, 0, 241, 422, 419,
  0, 0, 625, 603, 0, 628, 617, 791, 0, 794, 409, 407, 0, 0, 609, 618, 0, 427, 411, 419, 0, 427,
  658, 616, 0, 649, 621, 0, 0, 413, 429, 398, 423, 0, 0, 244, 295, 414, 0, 424]

theorem paths_eq : openPaths subDepth (top 74) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 74) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 5 6 7 10 11 12 14 16 20 21 23 24 28 29 32 35 36 38 39 43 44 47 52
  53 56 58 62 63 65 66 67 70 75 78 79 83 85 90 94 99 101 103 107 109 113 117
  121 126 129 130 133 134 137 139 142 143 145 147 148 152 156 161 166 167 170
  173 176 178 182 183 185 186 190 191 194 199 203 206 208 212 215 219 223 224
  226 227 228 230 231 235 236 239 242 244 246 247 251 253 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 74) :=
  covered_of_runs_from hV (top_valid 74) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part074
