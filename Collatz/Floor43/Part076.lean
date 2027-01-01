import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 76 of 290 (202 runs). -/

namespace Collatz.Floor43.Part076

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  134, 390, 294, 166, 422, 230, 486, 46, 302, 430, 110, 366, 350, 222, 478, 62, 318, 190, 446, 254,
  510, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 417, 97, 353, 9, 265, 137, 393, 73, 329, 201,
  457, 41, 169, 425, 105, 361, 233, 489, 25, 281, 153, 409, 89, 345, 217, 473, 57, 313, 121, 249,
  505, 45, 301, 429, 109, 365, 29, 285, 349, 221, 477, 61, 317, 189, 445, 125, 381, 253, 509, 7,
  263, 327, 199, 455, 151, 407, 87, 343, 215, 471, 119, 375, 247, 31, 287, 63, 319, 191, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 251, 264, 426, 0, 418, 413, 0, 433, 401, 432, 0, 0, 678, 624, 0, 415, 423, 255, 0, 242, 630,
  605, 0, 0, 415, 419, 419, 398, 0, 0, 244, 243, 446, 0, 406, 0, 407, 415, 409, 0, 407, 660, 620,
  0, 0, 642, 604, 800, 0, 830, 411, 422, 0, 0, 634, 635, 0, 613, 608, 425, 0, 454, 605, 624, 0, 0,
  399, 434, 599, 0, 663, 780, 780, 0, 0, 419, 422, 602, 0, 601, 419, 414, 0, 0, 250, 251, 603, 0,
  645, 419, 415, 0, 404, 0, 429, 249, 242, 0, 0, 450, 420, 960, 0, 977, 779, 789, 0, 0, 606, 619,
  798, 0, 780, 612, 621, 0, 0, 788, 799, 416, 0, 412, 624, 622, 0, 0, 422, 434, 616, 631, 0, 0,
  418, 413, 433, 0, 450, 607, 613, 0, 0, 798, 780, 614, 0, 623, 622, 626, 0, 0, 447, 424, 241, 0,
  251, 407, 419, 0, 0, 785, 800, 649, 0, 646, 615, 611, 0, 0, 418, 414, 428, 0, 435, 247, 240, 0,
  446, 411, 0, 638, 0, 602, 419, 409, 0, 606, 0, 607, 422, 415, 0, 438, 0, 414, 259, 250, 0, 0,
  408, 405, 0, 267, 249, 416, 0, 435, 404, 432, 0, 0, 404, 417, 622, 0, 624, 646, 617, 0, 0, 778,
  809, 418, 0, 437, 613, 611, 0, 0, 419, 421, 255, 0, 251, 611, 638, 0, 0, 422, 425, 250, 247, 0,
  0, 443, 452, 421, 0, 413, 418, 403, 0, 0, 631, 592, 597, 614, 0, 0, 411, 417, 430, 0, 420, 621,
  625, 0, 0, 791, 779, 607, 0, 620, 0, 426, 431, 605, 0, 619, 430, 423, 0, 240, 243, 0, 0, 425,
  424, 429, 0, 423, 653, 646, 0, 0, 409, 408, 409, 420, 0, 0, 244, 240]

theorem paths_eq : openPaths subDepth (top 76) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 76) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 17 21 22 26 28 33 37 39 42 43 46 47 48 50 51 55 56 58 59 62 64
  68 71 72 73 76 78 80 82 87 89 91 95 100 102 104 105 106 109 110 111 113 114
  115 118 119 120 123 124 128 130 134 137 139 142 143 144 146 147 148 152 156
  160 161 162 164 165 166 170 173 177 180 182 184 188 190 194 199 203 207 211
  213 215 216 217 220 221 222 225 226 230 234 235 239 244 246 249 253 254 255
  256 260 263 265 268 269 270 272 275 278 280 286 288 291 292 296 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 76) :=
  covered_of_runs_from hV (top_valid 76) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part076
