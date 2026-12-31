import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 250 of 290 (174 runs). -/

namespace Collatz.Floor43.Part250

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 192, 448, 288, 160, 416, 48, 304, 368, 240, 496, 72, 328, 168, 424, 104, 360,
  232, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 162, 98, 354, 18, 274, 146, 402, 82, 210, 466,
  50, 306, 178, 434, 114, 370, 242, 498, 138, 394, 74, 330, 458, 42, 298, 170, 426, 106, 362, 234,
  490, 26, 154, 410, 218, 474, 122, 378, 6, 262, 390, 70, 326, 38, 294, 166, 422, 102, 358, 230,
  486, 150, 406, 86, 342, 470]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  614, 0, 614, 801, 783, 0, 0, 412, 413, 644, 0, 631, 611, 0, 602, 437, 419, 0, 406, 0, 415, 433,
  417, 0, 0, 609, 618, 240, 0, 239, 435, 404, 0, 0, 416, 413, 420, 0, 440, 631, 615, 0, 264, 0,
  236, 421, 407, 0, 431, 0, 435, 251, 249, 0, 0, 402, 417, 656, 0, 633, 423, 428, 0, 0, 423, 407,
  604, 0, 638, 765, 789, 0, 0, 617, 599, 626, 0, 608, 418, 398, 0, 0, 234, 252, 429, 0, 411, 423,
  413, 0, 0, 612, 631, 442, 0, 426, 0, 423, 418, 241, 0, 264, 621, 0, 623, 820, 784, 0, 0, 417,
  432, 655, 0, 604, 422, 422, 0, 618, 0, 645, 413, 417, 0, 0, 969, 977, 789, 0, 770, 644, 615, 0,
  0, 815, 787, 617, 0, 622, 812, 789, 0, 0, 413, 427, 602, 0, 623, 328, 0, 244, 422, 417, 0, 0,
  660, 602, 417, 0, 428, 0, 442, 410, 639, 0, 617, 421, 426, 0, 0, 624, 602, 821, 0, 804, 423, 436,
  0, 0, 645, 630, 414, 0, 410, 260, 243, 0, 0, 416, 429, 605, 611, 0, 0, 422, 415, 0, 236, 251,
  423, 0, 429, 0, 421, 406, 245, 0, 260, 615, 0, 614, 408, 412, 0, 423, 0, 406, 258, 253, 0, 0,
  427, 433, 0, 406, 420, 632, 0, 626, 420, 428, 0, 0, 266, 248, 605, 0, 638, 769, 790, 0, 0, 423,
  420, 608, 0, 610, 252, 0, 237, 418, 413, 0, 0, 641, 615, 422, 0, 439, 0, 415, 413]

theorem paths_eq : openPaths subDepth (top 250) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 250) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 4 7 9 11 12 14 16 20 22 26 30 34 36 39 40 45 48 52 57 59 61 65 68
  69 70 73 74 75 77 79 84 87 91 92 95 98 102 104 105 106 109 111 113 115 119
  121 124 125 126 128 129 130 133 134 135 137 138 139 142 144 146 149 154 155
  158 161 164 166 170 171 173 174 178 179 182 187 189 190 194 198 202 206 209
  211 215 220 223 225 227 229 234 236 237 238 241 243 245 249 253 254 257 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 250) :=
  covered_of_runs_from hV (top_valid 250) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part250
