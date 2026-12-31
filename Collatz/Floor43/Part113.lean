import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 113 of 290 (174 runs). -/

namespace Collatz.Floor43.Part113

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  65, 321, 449, 33, 289, 161, 417, 97, 353, 17, 145, 401, 209, 465, 9, 265, 393, 73, 329, 233, 489,
  3, 259, 323, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147, 403, 83, 339, 211,
  467, 51, 307, 179, 435, 115, 371, 243, 11, 267, 139, 395, 75, 331, 203, 459, 43, 299, 107, 235,
  491, 27, 283, 59, 315, 187, 123, 379, 7, 263, 135, 391, 71, 327, 199, 455, 39, 167, 423, 231,
  487, 55, 311, 119, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  665, 0, 630, 406, 416, 0, 438, 0, 419, 605, 631, 0, 0, 441, 419, 637, 0, 618, 800, 790, 0, 0,
  443, 443, 619, 0, 615, 423, 0, 423, 0, 628, 627, 431, 0, 409, 246, 0, 248, 424, 398, 0, 599, 620,
  0, 0, 433, 404, 419, 415, 0, 0, 248, 238, 408, 0, 409, 272, 0, 230, 411, 441, 0, 246, 239, 0, 0,
  412, 415, 409, 0, 422, 421, 420, 0, 0, 609, 622, 614, 0, 611, 769, 792, 0, 0, 430, 442, 610, 0,
  619, 424, 426, 0, 0, 242, 248, 615, 0, 608, 433, 421, 0, 0, 811, 786, 610, 0, 605, 616, 631, 0,
  0, 411, 412, 771, 0, 790, 634, 605, 0, 0, 986, 968, 800, 0, 806, 597, 618, 0, 0, 408, 456, 651,
  0, 634, 809, 784, 0, 0, 415, 431, 620, 0, 610, 413, 431, 0, 605, 0, 641, 412, 407, 0, 0, 242,
  239, 439, 0, 419, 772, 828, 0, 0, 599, 617, 634, 0, 608, 418, 432, 0, 0, 412, 422, 255, 0, 260,
  433, 0, 408, 0, 655, 609, 415, 0, 413, 254, 240, 0, 0, 411, 407, 428, 0, 429, 614, 642, 0, 0,
  462, 424, 456, 408, 0, 0, 252, 264, 0, 797, 777, 632, 0, 621, 619, 632, 0, 0, 434, 419, 258, 0,
  235, 435, 435, 0, 0, 410, 435, 605, 0, 633, 420, 428, 0, 603, 0, 619, 412, 423, 0, 262, 245, 0,
  0, 410, 426, 0, 431, 422, 244, 0, 256, 410, 0, 411, 0, 639, 614, 433, 0, 417]

theorem paths_eq : openPaths subDepth (top 113) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 113) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 8 10 14 17 18 19 22 24 26 29 32 35 39 42 43 47 49 54 59 63 68 71 73
  77 78 80 81 82 85 87 89 91 96 98 100 103 104 105 107 108 109 113 114 116
  117 118 121 122 123 125 126 127 131 134 135 136 139 141 143 145 149 151 156
  159 160 163 164 165 167 169 173 177 181 182 185 190 192 195 196 200 202 208
  209 210 212 213 214 218 222 226 228 230 232 236 238 244 247 251 256 257 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 113) :=
  covered_of_runs_from hV (top_valid 113) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part113
