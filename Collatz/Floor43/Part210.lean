import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 210 of 290 (174 runs). -/

namespace Collatz.Floor43.Part210

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 328, 200, 456, 40, 296, 168, 424, 104, 360, 232, 488, 24, 280, 408, 88, 344, 4, 260, 132,
  388, 68, 324, 196, 452, 36, 292, 100, 228, 484, 20, 148, 404, 84, 340, 212, 468, 52, 308, 180,
  436, 116, 372, 244, 500, 12, 268, 396, 76, 332, 44, 300, 172, 428, 108, 364, 236, 492, 156, 412,
  92, 348, 476, 60, 316, 130, 386, 66, 322, 194, 450, 98, 354, 226, 306, 178, 434, 242, 498, 10,
  266, 42, 298, 170, 106, 362]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  245, 235, 0, 0, 449, 413, 424, 0, 429, 420, 419, 0, 0, 614, 604, 633, 0, 623, 784, 793, 0, 0,
  421, 430, 613, 0, 638, 422, 425, 0, 0, 250, 255, 622, 0, 630, 439, 412, 0, 0, 618, 616, 418, 0,
  429, 0, 429, 421, 242, 0, 241, 409, 431, 0, 600, 0, 602, 428, 431, 0, 0, 253, 240, 422, 0, 407,
  801, 841, 0, 0, 648, 614, 610, 0, 609, 429, 438, 0, 0, 450, 417, 260, 0, 247, 421, 0, 414, 0,
  619, 612, 444, 0, 425, 431, 407, 0, 610, 0, 603, 414, 431, 0, 0, 414, 406, 628, 0, 612, 797, 814,
  0, 0, 595, 612, 600, 0, 616, 797, 802, 0, 0, 423, 446, 632, 0, 610, 611, 610, 0, 0, 777, 808,
  788, 0, 781, 973, 994, 0, 0, 629, 611, 427, 0, 428, 0, 414, 439, 248, 0, 238, 407, 414, 0, 405,
  421, 0, 0, 602, 612, 431, 0, 424, 251, 243, 0, 0, 628, 637, 778, 0, 796, 429, 408, 0, 0, 633,
  610, 0, 251, 238, 425, 0, 430, 645, 607, 0, 0, 419, 418, 419, 426, 0, 0, 419, 433, 238, 0, 255,
  615, 0, 626, 444, 426, 0, 0, 425, 413, 605, 0, 636, 794, 822, 0, 0, 633, 608, 425, 420, 0, 0,
  641, 628, 419, 0, 415, 0, 412, 423, 427, 0, 409, 619, 608, 0, 407, 439, 0, 0, 272, 259, 257, 0,
  286, 442, 426, 0, 0, 410, 416, 595, 0, 608, 411, 419, 0, 403, 0, 432, 262, 276, 0]

theorem paths_eq : openPaths subDepth (top 210) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 210) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 15 17 18 19 22 24 26 28 33 35 37 41 44 47 51 54 56 58 63 66 67
  70 71 72 74 76 80 84 88 89 92 94 98 100 104 107 108 109 112 113 114 116 117
  118 121 123 125 126 127 130 131 132 134 135 136 139 140 143 146 150 153 157
  158 161 166 167 168 170 171 175 176 180 183 184 188 190 194 198 200 202 206
  209 210 211 214 215 217 221 224 227 230 232 235 240 244 248 251 253 257 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 210) :=
  covered_of_runs_from hV (top_valid 210) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part210
