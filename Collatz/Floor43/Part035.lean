import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 35 of 290 (174 runs). -/

namespace Collatz.Floor43.Part035

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  256, 128, 384, 192, 448, 32, 288, 160, 416, 96, 352, 224, 480, 16, 272, 336, 208, 464, 4, 260,
  324, 196, 452, 36, 292, 164, 420, 100, 356, 228, 484, 20, 276, 404, 84, 340, 244, 500, 12, 268,
  140, 396, 76, 332, 460, 44, 300, 172, 428, 108, 364, 236, 492, 28, 156, 412, 220, 476, 60, 316,
  188, 444, 124, 380, 252, 508, 194, 450, 34, 290, 98, 226, 482, 170, 426, 106, 362, 234, 26, 282,
  154, 58, 314, 122, 378, 250, 506]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  424, 0, 415, 413, 417, 0, 0, 655, 621, 0, 424, 428, 254, 0, 244, 412, 415, 0, 0, 246, 244, 608,
  0, 650, 433, 415, 0, 0, 416, 404, 610, 0, 618, 779, 783, 0, 0, 618, 612, 249, 0, 254, 416, 420,
  0, 0, 429, 426, 422, 0, 455, 614, 616, 0, 234, 0, 249, 428, 416, 0, 0, 416, 410, 420, 0, 421,
  606, 615, 0, 0, 679, 611, 768, 0, 783, 406, 418, 0, 0, 646, 619, 441, 0, 407, 264, 263, 0, 0,
  625, 619, 422, 0, 406, 623, 634, 0, 0, 420, 404, 423, 422, 0, 0, 249, 252, 420, 0, 414, 239, 0,
  249, 417, 425, 0, 0, 406, 433, 628, 0, 620, 792, 780, 0, 0, 611, 628, 631, 0, 603, 427, 443, 0,
  421, 0, 422, 659, 615, 0, 0, 818, 817, 777, 0, 790, 967, 982, 0, 0, 409, 424, 639, 0, 622, 796,
  785, 0, 0, 610, 599, 426, 0, 429, 0, 634, 601, 412, 0, 451, 249, 0, 241, 409, 411, 0, 0, 249,
  261, 434, 0, 483, 470, 427, 0, 0, 641, 613, 637, 0, 631, 417, 420, 0, 0, 615, 622, 837, 0, 782,
  404, 449, 0, 0, 237, 244, 411, 0, 432, 249, 252, 0, 421, 419, 0, 608, 0, 599, 438, 422, 0, 414,
  404, 0, 0, 261, 261, 430, 0, 422, 658, 640, 0, 0, 424, 408, 427, 416, 0, 0, 615, 604, 427, 0,
  444, 608, 0, 601, 421, 425, 0, 770, 788, 0, 0, 623, 704, 635, 0, 611, 423, 415, 0]

theorem paths_eq : openPaths subDepth (top 35) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 35) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 8 11 15 20 23 25 29 32 33 34 37 38 42 46 48 51 52 57 61 63 66 67 70
  71 72 74 75 79 80 83 88 89 92 94 98 100 105 110 115 117 119 120 121 124 125
  126 128 130 134 136 139 140 141 143 144 145 148 150 152 153 154 157 158 161
  164 167 171 176 179 181 185 186 188 190 194 195 197 198 203 207 211 215 217
  220 225 228 229 233 235 239 242 245 247 249 250 253 254 255 257 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 35) :=
  covered_of_runs_from hV (top_valid 35) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part035
