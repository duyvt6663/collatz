import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 178 of 290 (174 runs). -/

namespace Collatz.Floor43.Part178

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  256, 128, 384, 192, 448, 32, 288, 160, 416, 96, 352, 224, 480, 16, 272, 144, 400, 80, 336, 208,
  464, 48, 304, 176, 112, 368, 240, 496, 8, 264, 136, 392, 72, 328, 200, 456, 40, 168, 424, 232,
  488, 216, 472, 56, 312, 120, 248, 504, 4, 260, 132, 388, 68, 324, 196, 452, 164, 420, 100, 356,
  484, 52, 180, 436, 244, 500, 6, 262, 326, 198, 454, 166, 422, 142, 398, 78, 334, 462, 30, 286,
  94, 350, 222, 478, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  408, 0, 415, 410, 411, 0, 0, 612, 603, 0, 425, 416, 236, 0, 241, 420, 418, 0, 0, 259, 248, 626,
  0, 652, 426, 427, 0, 0, 439, 427, 627, 0, 634, 799, 800, 0, 0, 619, 602, 801, 0, 787, 625, 638,
  0, 0, 965, 970, 800, 0, 798, 636, 601, 0, 0, 396, 474, 617, 0, 607, 794, 792, 0, 0, 458, 415,
  611, 0, 609, 415, 412, 0, 657, 0, 633, 790, 786, 0, 0, 415, 428, 609, 0, 618, 784, 778, 0, 0,
  604, 615, 615, 0, 601, 417, 422, 0, 0, 247, 242, 427, 0, 413, 420, 414, 0, 0, 610, 615, 409, 0,
  419, 0, 618, 610, 416, 0, 405, 242, 0, 249, 413, 423, 0, 0, 427, 423, 242, 0, 247, 403, 417, 0,
  0, 259, 248, 0, 451, 417, 618, 619, 0, 0, 421, 436, 243, 0, 258, 425, 402, 0, 0, 422, 411, 644,
  0, 622, 634, 613, 0, 0, 439, 421, 610, 0, 651, 791, 783, 0, 242, 246, 0, 0, 405, 443, 626, 0,
  625, 419, 419, 0, 415, 0, 408, 422, 0, 411, 0, 642, 606, 449, 0, 434, 267, 0, 245, 411, 441, 0,
  0, 240, 251, 424, 0, 419, 431, 424, 0, 0, 428, 412, 631, 0, 625, 250, 0, 253, 406, 407, 0, 241,
  0, 240, 422, 420, 0, 0, 606, 634, 421, 0, 409, 0, 403, 416, 0, 418, 430, 604, 0, 602, 630, 0,
  612, 774, 786, 0, 0, 414, 411, 616, 0, 622, 420, 0, 436, 424, 406, 0, 0, 608, 646]

theorem paths_eq : openPaths subDepth (top 178) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 178) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 8 11 15 20 23 25 29 32 33 34 37 38 39 41 42 43 46 47 48 50 51 52 56
  59 60 61 64 66 68 70 74 75 76 79 81 83 84 85 88 89 90 92 94 99 102 106
  107 110 113 116 120 124 128 133 137 139 143 147 151 153 155 156 157 161 164
  165 166 169 174 176 178 182 185 188 191 195 200 204 208 210 212 216 221 226
  227 230 233 236 239 240 242 243 244 247 249 251 254 256 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 178) :=
  covered_of_runs_from hV (top_valid 178) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part178
