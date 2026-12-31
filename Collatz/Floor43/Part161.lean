import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 161 of 290 (174 runs). -/

namespace Collatz.Floor43.Part161

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 160, 416, 96, 352, 480, 16, 272, 144, 400, 80, 336,
  208, 464, 48, 176, 432, 240, 496, 8, 264, 40, 296, 424, 104, 360, 24, 280, 344, 216, 472, 56,
  312, 184, 440, 120, 376, 248, 504, 36, 292, 356, 228, 484, 276, 148, 404, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 214, 470, 54, 310, 118, 246, 502, 14, 270, 142, 398, 78, 334, 46, 302,
  174, 190, 446, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 606, 623, 787, 0, 819, 429, 419, 0, 0, 625, 628, 591, 0, 653, 790, 780, 0, 0, 786, 777, 983,
  0, 979, 416, 426, 0, 0, 637, 593, 809, 0, 771, 596, 670, 0, 0, 641, 615, 421, 0, 417, 0, 403,
  479, 802, 0, 798, 604, 635, 0, 0, 602, 615, 424, 0, 413, 257, 242, 0, 0, 417, 413, 417, 0, 410,
  634, 611, 0, 0, 398, 414, 616, 621, 0, 0, 414, 421, 0, 262, 239, 412, 0, 409, 433, 417, 0, 0,
  237, 255, 618, 0, 619, 408, 410, 0, 411, 0, 429, 234, 233, 0, 0, 420, 413, 0, 243, 246, 421, 0,
  410, 406, 430, 0, 0, 425, 424, 608, 0, 636, 624, 626, 0, 0, 786, 769, 424, 0, 428, 606, 611, 0,
  0, 438, 441, 250, 0, 254, 606, 630, 0, 0, 418, 434, 0, 240, 250, 404, 0, 416, 409, 416, 0, 0,
  425, 440, 610, 0, 636, 0, 420, 440, 418, 0, 421, 610, 614, 0, 460, 443, 0, 0, 245, 243, 411, 0,
  440, 241, 239, 0, 0, 643, 635, 408, 0, 419, 422, 416, 0, 0, 597, 615, 779, 0, 805, 614, 643, 0,
  426, 0, 419, 247, 276, 0, 0, 414, 408, 251, 0, 246, 426, 0, 432, 0, 627, 617, 459, 0, 440, 417,
  406, 0, 0, 649, 632, 782, 0, 801, 599, 606, 0, 0, 605, 635, 416, 0, 448, 424, 0, 418, 591, 636,
  0, 0, 411, 430, 412, 0, 417, 245, 249, 0, 0, 434, 409, 598, 0, 679, 414, 424, 0]

theorem paths_eq : openPaths subDepth (top 161) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 161) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 5 6 10 11 12 14 15 16 19 20 21 23 24 28 29 30 32 33 34 37 38 41 44
  45 47 48 49 52 53 56 61 63 66 67 71 73 77 81 84 89 92 94 98 103 107 111
  115 117 119 120 121 124 125 126 129 130 134 138 139 143 147 150 154 156 158
  161 164 166 169 174 178 182 185 187 191 192 194 195 196 200 205 209 214 215
  218 220 224 225 227 228 229 232 233 236 239 241 245 248 253 255 257 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 161) :=
  covered_of_runs_from hV (top_valid 161) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part161
