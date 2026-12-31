import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 232 of 290 (174 runs). -/

namespace Collatz.Floor43.Part232

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 65, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 273, 145, 81, 337, 5, 261, 133,
  69, 325, 37, 293, 165, 421, 101, 357, 229, 485, 149, 405, 85, 341, 213, 53, 309, 269, 141, 397,
  77, 333, 205, 461, 45, 301, 173, 429, 109, 365, 237, 493, 29, 285, 349, 221, 477, 61, 317, 189,
  445, 125, 381, 253, 509, 3, 259, 35, 291, 419, 99, 355, 43, 171, 427, 235, 491, 91, 347, 475, 59,
  315, 187, 443, 123, 379]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  424, 0, 406, 247, 243, 0, 412, 425, 0, 614, 0, 632, 412, 431, 0, 0, 819, 799, 645, 0, 603, 609,
  611, 0, 0, 420, 449, 249, 0, 237, 424, 412, 0, 0, 412, 413, 601, 0, 619, 400, 422, 0, 0, 636,
  624, 415, 0, 420, 0, 401, 420, 259, 0, 242, 430, 407, 0, 0, 634, 626, 437, 0, 408, 0, 411, 420,
  240, 0, 249, 601, 0, 622, 423, 441, 0, 0, 245, 269, 407, 0, 445, 803, 837, 0, 0, 661, 620, 600,
  0, 645, 438, 411, 0, 406, 443, 0, 0, 251, 237, 427, 0, 406, 605, 615, 0, 0, 423, 408, 246, 245,
  0, 0, 416, 431, 407, 414, 0, 0, 427, 422, 596, 0, 611, 606, 654, 0, 0, 420, 415, 645, 0, 615,
  786, 818, 0, 0, 792, 825, 615, 0, 634, 612, 627, 0, 0, 411, 421, 775, 0, 813, 626, 615, 0, 0,
  977, 985, 782, 0, 795, 244, 250, 0, 0, 412, 418, 412, 0, 429, 406, 408, 0, 0, 641, 630, 644, 0,
  681, 806, 805, 0, 0, 421, 436, 604, 0, 631, 431, 410, 0, 0, 248, 269, 603, 0, 606, 409, 417, 0,
  0, 433, 422, 257, 0, 240, 612, 646, 0, 0, 423, 430, 424, 421, 0, 0, 253, 246, 439, 0, 416, 424,
  0, 428, 0, 619, 646, 437, 0, 419, 241, 0, 243, 413, 404, 0, 632, 0, 624, 409, 429, 0, 416, 0,
  432, 628, 603, 0, 0, 442, 442, 638, 0, 605, 795, 793, 0, 0, 436, 425, 606, 0, 612]

theorem paths_eq : openPaths subDepth (top 232) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 232) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 16 17 18 20 21 22 26 30 34 36 38 40 44 47 50 54 58 59 62 65 69
  71 73 78 81 82 85 86 87 89 91 94 99 102 103 107 112 114 118 120 122 123 124
  128 131 132 133 136 137 138 140 141 142 146 147 149 150 151 154 155 156 158
  160 165 168 172 173 174 176 177 178 181 183 185 187 192 194 196 200 204 205
  209 211 216 219 223 224 227 231 234 236 238 242 244 248 251 252 253 256 258
  260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 232) :=
  covered_of_runs_from hV (top_valid 232) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part232
