import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 198 of 290 (174 runs). -/

namespace Collatz.Floor43.Part198

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  148, 404, 308, 180, 436, 244, 500, 12, 268, 76, 332, 204, 460, 364, 236, 492, 60, 316, 444, 124,
  380, 34, 162, 418, 226, 482, 146, 402, 82, 338, 466, 50, 306, 178, 434, 114, 370, 242, 498, 198,
  454, 38, 294, 102, 230, 486, 22, 150, 406, 214, 470, 54, 310, 182, 438, 118, 374, 246, 502, 14,
  270, 142, 398, 78, 334, 206, 462, 174, 430, 110, 366, 238, 30, 286, 158, 94, 350, 222, 478, 62,
  318, 190, 446, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 248, 245, 442, 0, 420, 430, 0, 451, 415, 423, 0, 0, 618, 612, 0, 429, 409, 243, 0, 242, 395,
  438, 0, 0, 613, 616, 0, 620, 636, 786, 0, 785, 423, 415, 0, 0, 628, 624, 0, 419, 420, 402, 0,
  420, 646, 613, 0, 606, 636, 0, 0, 401, 444, 416, 417, 0, 0, 250, 245, 425, 0, 436, 0, 408, 417,
  623, 603, 0, 0, 411, 420, 0, 266, 253, 432, 0, 415, 260, 0, 240, 422, 423, 0, 0, 604, 613, 449,
  0, 396, 0, 415, 417, 607, 0, 614, 419, 433, 0, 0, 637, 602, 779, 0, 785, 425, 441, 0, 0, 613,
  613, 412, 0, 415, 260, 261, 0, 415, 413, 0, 0, 255, 263, 420, 0, 413, 276, 237, 0, 409, 408, 0,
  598, 0, 614, 430, 415, 0, 0, 410, 426, 636, 629, 0, 0, 415, 428, 0, 250, 247, 450, 0, 402, 244,
  248, 0, 0, 417, 412, 430, 0, 410, 622, 601, 0, 0, 627, 625, 411, 0, 408, 618, 610, 0, 0, 782,
  775, 423, 0, 411, 248, 257, 0, 0, 635, 610, 420, 0, 407, 412, 413, 0, 0, 607, 638, 813, 0, 801,
  633, 645, 0, 415, 409, 0, 0, 239, 250, 414, 0, 418, 649, 633, 0, 0, 407, 427, 432, 432, 0, 0,
  600, 590, 418, 0, 414, 0, 622, 627, 809, 0, 784, 427, 410, 0, 0, 636, 633, 617, 0, 615, 414, 405,
  0, 0, 614, 633, 806, 0, 793, 962, 964, 0, 0, 806, 798, 626, 0, 621, 813, 784, 0]

theorem paths_eq : openPaths subDepth (top 198) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 198) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 17 21 25 26 28 29 30 32 33 37 38 41 44 46 48 49 53 55 60 64 66
  67 71 75 80 85 86 89 92 95 97 101 102 104 105 109 110 113 117 122 126 130
  134 136 140 142 146 150 154 159 162 163 166 167 170 172 175 176 177 181 185
  188 190 194 195 197 198 199 202 207 210 211 215 217 221 224 227 228 230 231
  235 236 237 239 241 245 246 248 249 250 253 254 255 257 258 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 198) :=
  covered_of_runs_from hV (top_valid 198) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part198
