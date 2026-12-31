import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 134 of 290 (174 runs). -/

namespace Collatz.Floor43.Part134

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  192, 448, 32, 288, 96, 224, 480, 168, 424, 104, 360, 232, 24, 280, 152, 56, 312, 120, 376, 248,
  504, 2, 258, 322, 194, 450, 34, 290, 162, 418, 98, 354, 226, 482, 18, 274, 402, 82, 338, 242,
  498, 10, 266, 138, 394, 74, 330, 458, 42, 298, 170, 426, 106, 362, 234, 490, 26, 154, 410, 218,
  474, 58, 314, 186, 442, 122, 378, 250, 506, 14, 270, 334, 206, 462, 30, 286, 158, 414, 94, 350,
  222, 478, 190, 446, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 425, 439, 241, 0, 243, 430, 421, 0, 0, 237, 231, 0, 406, 439, 607, 624, 0, 0, 434, 432, 0,
  425, 418, 239, 0, 309, 423, 440, 0, 0, 611, 603, 449, 0, 408, 0, 443, 404, 640, 0, 626, 428, 419,
  0, 612, 667, 0, 0, 423, 405, 0, 806, 799, 595, 0, 612, 612, 645, 0, 0, 424, 430, 250, 233, 0, 0,
  418, 412, 408, 0, 412, 419, 419, 0, 0, 613, 619, 612, 0, 606, 803, 782, 0, 0, 447, 420, 601, 0,
  619, 399, 413, 0, 0, 250, 252, 625, 0, 598, 421, 421, 0, 0, 626, 623, 423, 0, 421, 0, 414, 421,
  246, 0, 240, 414, 407, 0, 246, 234, 0, 0, 414, 419, 424, 0, 438, 596, 629, 0, 0, 770, 796, 618,
  0, 624, 608, 632, 0, 0, 416, 426, 417, 414, 0, 0, 606, 621, 803, 0, 789, 801, 773, 0, 0, 965,
  987, 411, 0, 465, 625, 602, 0, 0, 823, 813, 627, 0, 620, 418, 417, 0, 613, 0, 615, 422, 411, 0,
  235, 237, 0, 0, 413, 445, 251, 0, 250, 432, 407, 0, 0, 433, 419, 605, 0, 616, 621, 617, 0, 0,
  418, 459, 635, 0, 606, 772, 807, 0, 273, 272, 0, 0, 411, 430, 411, 0, 408, 418, 408, 0, 0, 624,
  615, 0, 429, 413, 246, 0, 247, 614, 614, 0, 0, 411, 432, 424, 0, 411, 613, 623, 0, 0, 789, 803,
  610, 0, 632, 413, 0, 442, 247, 252, 0, 0, 427, 429, 658, 0, 626, 419, 429, 0]

theorem paths_eq : openPaths subDepth (top 134) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 134) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 14 16 20 23 27 31 32 35 38 41 43 46 50 52 53 54 56 57 58 62 67 69
  72 76 77 78 80 81 82 85 87 89 91 96 98 100 104 107 110 114 118 123 126 127
  130 131 132 134 135 136 140 142 146 147 149 150 151 154 155 156 159 160 163
  164 165 167 169 173 175 181 185 190 192 194 195 196 200 203 204 205 208 213
  216 220 221 224 228 229 233 236 238 241 242 243 245 248 253 255 257 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 134) :=
  covered_of_runs_from hV (top_valid 134) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part134
