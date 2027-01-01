import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 207 of 290 (174 runs). -/

namespace Collatz.Floor43.Part207

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  5, 261, 69, 325, 197, 453, 101, 229, 485, 53, 309, 181, 117, 373, 141, 397, 45, 173, 429, 237,
  493, 139, 395, 75, 331, 203, 43, 299, 171, 427, 107, 363, 235, 491, 283, 155, 411, 219, 475, 7,
  263, 135, 391, 71, 327, 199, 455, 167, 423, 103, 359, 487, 23, 279, 407, 87, 343, 215, 471, 55,
  311, 183, 439, 119, 375, 247, 503, 271, 143, 399, 207, 463, 47, 303, 175, 431, 111, 367, 239,
  495, 31, 287, 351, 223, 479, 191, 447]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  612, 0, 620, 438, 415, 0, 792, 765, 0, 0, 622, 616, 613, 0, 632, 415, 404, 0, 421, 0, 412, 0,
  626, 612, 435, 0, 417, 426, 0, 440, 604, 593, 0, 0, 428, 431, 422, 439, 0, 0, 254, 255, 433, 420,
  0, 0, 245, 233, 413, 429, 0, 605, 0, 616, 421, 423, 0, 250, 238, 0, 0, 418, 412, 0, 431, 429,
  250, 0, 232, 412, 424, 0, 0, 616, 615, 411, 0, 445, 0, 427, 434, 626, 0, 663, 795, 781, 0, 0,
  625, 625, 606, 0, 605, 416, 408, 0, 0, 250, 260, 427, 0, 418, 0, 411, 414, 427, 0, 448, 650, 599,
  0, 410, 418, 0, 0, 252, 269, 0, 246, 250, 411, 0, 433, 432, 424, 0, 0, 609, 628, 634, 0, 611,
  412, 412, 0, 0, 623, 614, 792, 0, 785, 252, 0, 257, 408, 418, 0, 0, 618, 618, 428, 0, 414, 0,
  418, 413, 620, 0, 618, 411, 431, 0, 416, 0, 411, 796, 779, 0, 0, 606, 624, 594, 0, 610, 428, 441,
  0, 0, 406, 420, 625, 0, 625, 798, 796, 0, 0, 614, 622, 817, 0, 798, 1000, 1006, 0, 0, 828, 801,
  605, 0, 639, 0, 416, 409, 405, 0, 420, 643, 604, 0, 419, 415, 0, 0, 242, 260, 420, 0, 421, 240,
  253, 0, 0, 630, 609, 423, 0, 416, 433, 433, 0, 0, 615, 612, 798, 0, 784, 634, 639, 0, 0, 256,
  250, 427, 0, 421, 421, 417, 0, 0, 432, 441, 598, 0, 619, 236, 0, 258, 422, 418, 0]

theorem paths_eq : openPaths subDepth (top 207) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 207) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 6 7 10 11 12 14 16 20 23 26 29 31 35 37 42 47 51 53 55 61 64 68 73
  74 77 80 83 84 85 88 89 90 92 94 99 103 105 108 109 112 118 122 124 128 129
  131 133 137 138 140 143 148 149 152 155 158 160 164 165 166 169 170 171 173
  175 179 182 183 184 187 188 189 191 192 193 196 197 198 200 203 206 208 211
  216 220 224 227 229 233 234 236 237 238 243 246 250 252 254 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 207) :=
  covered_of_runs_from hV (top_valid 207) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part207
