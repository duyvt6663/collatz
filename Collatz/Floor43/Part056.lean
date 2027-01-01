import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 56 of 290 (174 runs). -/

namespace Collatz.Floor43.Part056

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 160, 416, 96, 352, 224, 16, 272, 144, 80, 336, 208, 464, 48,
  304, 176, 432, 112, 368, 240, 496, 8, 136, 392, 200, 456, 40, 296, 168, 424, 104, 360, 232, 488,
  24, 280, 88, 216, 472, 184, 440, 132, 388, 68, 324, 452, 36, 292, 164, 420, 100, 356, 228, 484,
  20, 148, 404, 212, 468, 134, 390, 294, 166, 422, 230, 486, 46, 302, 430, 110, 366, 350, 222, 478,
  62, 318, 190, 446, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 425, 443, 240, 0, 247, 610, 628, 0, 0, 430, 432, 430, 0, 441, 613, 618, 0, 0, 786, 809, 621,
  0, 641, 414, 0, 423, 251, 239, 0, 0, 419, 459, 609, 0, 620, 424, 419, 0, 431, 0, 417, 632, 602,
  0, 0, 423, 429, 634, 653, 0, 0, 791, 787, 436, 0, 444, 611, 614, 0, 0, 615, 620, 443, 0, 415,
  634, 614, 0, 0, 793, 792, 972, 0, 1013, 793, 817, 0, 0, 621, 610, 841, 0, 786, 429, 423, 0, 609,
  0, 615, 408, 408, 0, 252, 252, 0, 0, 412, 443, 253, 0, 241, 418, 416, 0, 0, 405, 423, 629, 0,
  610, 636, 643, 0, 0, 430, 405, 611, 0, 620, 781, 812, 0, 0, 408, 434, 256, 0, 245, 423, 0, 431,
  0, 630, 616, 401, 0, 427, 424, 0, 420, 261, 236, 0, 0, 242, 237, 415, 0, 437, 618, 608, 0, 0,
  422, 421, 438, 417, 0, 0, 604, 602, 418, 0, 409, 625, 597, 0, 0, 781, 823, 424, 0, 432, 645, 610,
  0, 0, 419, 418, 246, 0, 244, 444, 420, 0, 645, 0, 615, 416, 415, 0, 246, 248, 0, 0, 403, 419,
  254, 268, 0, 0, 419, 413, 0, 427, 419, 432, 0, 423, 628, 611, 0, 424, 409, 0, 0, 251, 242, 617,
  0, 627, 422, 409, 0, 435, 0, 442, 237, 278, 0, 0, 410, 422, 402, 416, 0, 0, 404, 409, 593, 0,
  618, 608, 623, 0, 0, 768, 789, 419, 0, 416, 613, 627, 0, 616, 649, 0, 0, 409, 412]

theorem paths_eq : openPaths subDepth (top 56) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 56) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 16 19 20 21 23 26 31 33 35 37 41 43 47 49 52 53 54 57 58 61 62
  65 67 70 71 72 74 75 76 79 80 81 83 84 87 89 91 97 101 106 108 110 111 112
  116 119 120 121 124 128 133 134 137 140 146 150 151 155 157 161 164 166 169
  170 171 174 175 179 183 186 188 190 196 199 205 207 210 211 214 219 221 223
  227 232 234 238 240 242 243 244 247 248 249 252 253 255 256 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 56) :=
  covered_of_runs_from hV (top_valid 56) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part056
