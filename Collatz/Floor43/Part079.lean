import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 79 of 290 (202 runs). -/

namespace Collatz.Floor43.Part079

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  210, 466, 50, 306, 114, 242, 498, 10, 266, 138, 394, 74, 330, 42, 298, 170, 186, 442, 122, 378,
  250, 9, 265, 137, 393, 73, 329, 201, 457, 41, 297, 169, 105, 361, 185, 441, 121, 377, 249, 133,
  389, 69, 325, 453, 37, 293, 165, 421, 101, 357, 229, 485, 21, 277, 149, 405, 85, 341, 213, 469,
  53, 309, 181, 437, 373, 245, 501, 13, 269, 141, 397, 77, 333, 205, 461, 173, 429, 109, 365, 237,
  67, 195, 451, 35, 291, 163, 419, 227, 483, 19, 275, 147, 83, 339, 11, 139, 395, 203, 459, 107,
  363]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 438, 400, 248, 0, 246, 406, 427, 0, 0, 261, 260, 0, 407, 415, 678, 634, 0, 0, 414, 403, 419,
  0, 433, 613, 615, 0, 0, 805, 833, 622, 0, 641, 609, 616, 0, 0, 406, 432, 0, 428, 426, 595, 0,
  619, 418, 432, 0, 0, 418, 409, 279, 0, 259, 423, 413, 0, 0, 630, 611, 420, 0, 415, 0, 446, 419,
  604, 0, 637, 811, 792, 0, 0, 607, 609, 615, 0, 624, 427, 432, 0, 0, 252, 243, 413, 0, 415, 420,
  400, 0, 0, 601, 631, 419, 0, 412, 0, 418, 419, 248, 0, 248, 433, 406, 0, 0, 247, 259, 431, 0,
  436, 618, 617, 0, 0, 444, 420, 247, 0, 241, 439, 462, 0, 0, 630, 656, 416, 0, 431, 0, 407, 422,
  653, 0, 616, 415, 424, 0, 0, 616, 608, 803, 0, 790, 431, 419, 0, 0, 620, 636, 406, 0, 420, 246,
  264, 0, 0, 406, 443, 613, 0, 615, 781, 795, 0, 0, 636, 619, 790, 0, 798, 1018, 973, 0, 0, 783,
  811, 614, 0, 627, 785, 796, 0, 0, 616, 632, 608, 0, 621, 446, 420, 0, 415, 0, 426, 451, 451, 0,
  0, 620, 607, 419, 0, 421, 247, 241, 0, 0, 616, 641, 452, 0, 427, 420, 428, 0, 0, 599, 612, 862,
  0, 801, 603, 627, 0, 408, 406, 0, 0, 252, 252, 410, 0, 419, 620, 621, 0, 0, 425, 427, 436, 0,
  416, 0, 613, 622, 419, 0, 408, 791, 798, 0, 0, 609, 615, 630, 0, 616, 406, 429, 0, 423, 423, 0,
  0, 609, 607, 419, 0, 425, 611, 624, 0, 0, 426, 422, 430, 404, 0, 0, 243, 298, 449, 441, 0, 642,
  0, 652, 401, 421, 0, 250, 247, 0, 0, 418, 413, 420, 412, 0, 0, 234, 240]

theorem paths_eq : openPaths subDepth (top 79) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 79) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 14 16 20 23 25 28 29 30 32 33 34 38 41 44 46 50 54 58 59 62 65 68
  69 70 73 74 75 77 79 84 87 91 92 95 98 102 107 111 112 116 120 124 125 128
  131 134 136 140 141 143 144 148 149 152 157 159 161 162 163 166 167 168 170
  171 172 175 176 177 179 180 181 184 185 186 188 190 194 196 200 203 208 209
  212 214 218 219 221 222 223 226 231 234 235 239 242 245 248 249 250 253 254
  255 257 259 262 266 269 271 275 277 282 285 287 289 295 297 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 79) :=
  covered_of_runs_from hV (top_valid 79) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part079
