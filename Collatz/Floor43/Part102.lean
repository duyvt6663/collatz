import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 102 of 290 (174 runs). -/

namespace Collatz.Floor43.Part102

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  160, 416, 96, 352, 224, 16, 272, 144, 80, 336, 48, 304, 176, 432, 112, 368, 240, 496, 132, 388,
  292, 164, 420, 228, 484, 148, 404, 84, 340, 212, 52, 308, 180, 436, 116, 372, 244, 500, 12, 268,
  140, 396, 76, 332, 204, 460, 44, 300, 428, 108, 364, 28, 284, 156, 412, 348, 220, 476, 60, 316,
  188, 444, 124, 380, 252, 508, 82, 338, 178, 434, 114, 370, 498, 10, 266, 138, 394, 202, 458, 42,
  170, 426, 58, 314, 122, 250, 506]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  412, 402, 0, 0, 252, 239, 407, 0, 445, 608, 611, 0, 0, 406, 426, 415, 421, 0, 0, 625, 634, 421,
  0, 452, 0, 441, 409, 243, 0, 255, 627, 0, 613, 430, 449, 0, 0, 246, 246, 443, 0, 435, 819, 787,
  0, 0, 616, 616, 609, 0, 613, 407, 458, 0, 247, 0, 252, 415, 430, 0, 407, 413, 0, 0, 425, 429,
  609, 0, 628, 419, 0, 428, 248, 249, 0, 404, 413, 0, 0, 248, 239, 478, 0, 431, 607, 630, 0, 0,
  425, 414, 413, 416, 0, 0, 606, 599, 780, 0, 800, 644, 635, 0, 0, 627, 632, 407, 0, 414, 255, 270,
  0, 0, 422, 409, 646, 0, 628, 416, 407, 0, 0, 604, 637, 827, 0, 766, 401, 405, 0, 0, 661, 652,
  430, 0, 423, 269, 252, 0, 0, 617, 639, 445, 0, 446, 0, 422, 404, 245, 0, 249, 419, 417, 0, 833,
  822, 0, 0, 617, 650, 613, 0, 610, 433, 432, 0, 418, 0, 429, 413, 422, 0, 0, 611, 618, 784, 0,
  846, 958, 966, 0, 0, 797, 797, 621, 0, 624, 782, 770, 0, 0, 636, 622, 612, 0, 613, 418, 405, 0,
  415, 423, 0, 0, 239, 243, 256, 254, 0, 0, 420, 403, 610, 0, 624, 410, 447, 0, 437, 0, 430, 780,
  798, 0, 0, 614, 625, 603, 0, 624, 413, 416, 0, 434, 420, 0, 0, 621, 597, 419, 0, 416, 0, 604,
  631, 403, 0, 402, 458, 446, 0, 0, 241, 249, 0, 417, 425, 622, 597, 0, 0, 410, 423]

theorem paths_eq : openPaths subDepth (top 102) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 102) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 16 20 23 26 30 32 34 39 42 43 46 47 48 50 52 57 60 64 66 68 71
  75 80 84 85 89 91 95 96 98 99 100 103 104 107 112 114 116 118 122 123 125
  126 130 131 134 139 140 143 146 150 153 154 157 158 159 161 163 167 169 173
  174 176 177 178 181 182 183 185 186 187 190 191 192 194 196 199 204 209 212
  214 218 219 220 223 224 225 227 229 232 236 239 242 245 247 253 255 256 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 102) :=
  covered_of_runs_from hV (top_valid 102) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part102
