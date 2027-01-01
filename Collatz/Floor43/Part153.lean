import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 153 of 290 (202 runs). -/

namespace Collatz.Floor43.Part153

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  148, 404, 308, 180, 436, 244, 500, 12, 268, 76, 332, 204, 460, 364, 236, 492, 60, 316, 444, 124,
  380, 34, 162, 418, 226, 482, 146, 402, 82, 338, 466, 50, 306, 178, 434, 114, 370, 242, 498, 22,
  150, 406, 214, 470, 54, 310, 182, 438, 118, 374, 246, 502, 14, 270, 142, 398, 78, 334, 206, 462,
  174, 430, 110, 366, 238, 30, 286, 158, 94, 350, 222, 478, 62, 318, 190, 446, 126, 382, 254, 510,
  35, 163, 419, 227, 483, 83, 339, 467, 51, 307, 179, 435, 115, 371, 27, 283, 411, 91, 347, 251,
  507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  248, 244, 0, 0, 400, 435, 0, 422, 408, 424, 0, 425, 626, 627, 0, 414, 417, 0, 0, 247, 292, 433,
  0, 422, 633, 630, 0, 624, 640, 0, 0, 805, 790, 407, 0, 457, 622, 606, 0, 412, 434, 0, 0, 446,
  409, 626, 0, 674, 655, 0, 617, 419, 413, 0, 455, 0, 424, 250, 235, 0, 0, 427, 416, 424, 406, 0,
  619, 0, 642, 414, 411, 0, 251, 254, 0, 0, 418, 413, 0, 250, 249, 406, 0, 410, 606, 618, 0, 0,
  435, 413, 432, 422, 0, 0, 618, 649, 427, 0, 406, 608, 668, 0, 0, 788, 812, 441, 0, 428, 643, 626,
  0, 0, 424, 446, 238, 0, 250, 443, 423, 0, 615, 0, 627, 432, 411, 0, 242, 248, 0, 0, 421, 430,
  251, 0, 242, 423, 419, 0, 0, 433, 407, 605, 0, 642, 614, 592, 0, 0, 411, 421, 661, 0, 655, 766,
  791, 0, 0, 458, 418, 240, 0, 246, 604, 611, 0, 0, 402, 416, 426, 0, 419, 624, 616, 0, 0, 806,
  793, 620, 0, 606, 417, 0, 426, 249, 250, 0, 0, 418, 413, 640, 0, 605, 433, 406, 0, 413, 0, 435,
  626, 631, 0, 0, 408, 425, 637, 605, 0, 0, 779, 830, 405, 0, 444, 615, 644, 0, 0, 619, 640, 424,
  0, 432, 605, 632, 0, 0, 789, 793, 948, 0, 975, 769, 852, 0, 0, 612, 615, 806, 0, 772, 0, 410,
  413, 618, 612, 0, 0, 416, 418, 0, 236, 251, 428, 0, 422, 0, 610, 622, 409, 0, 413, 0, 425, 409,
  611, 0, 602, 402, 413, 0, 0, 652, 615, 827, 0, 799, 411, 423, 0, 0, 619, 603, 622, 0, 620, 415,
  411, 0, 417, 0, 419, 238, 245, 0, 0, 417, 418, 0, 243, 257, 420, 0, 410]

theorem paths_eq : openPaths subDepth (top 153) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 153) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 11 13 16 21 24 25 27 28 31 32 33 36 37 40 44 47 48 50 52 56 61 63 66
  68 70 76 80 84 85 89 91 95 98 100 103 104 105 108 109 113 117 120 122 124
  130 134 139 141 143 144 145 149 152 153 154 157 161 163 167 170 172 175 176
  177 179 182 187 189 191 193 197 199 203 205 208 209 210 213 214 217 218 221
  223 226 227 228 230 231 232 235 236 237 239 241 243 244 248 252 256 257 260
  263 266 268 272 273 275 276 280 281 282 284 286 290 295 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 153) :=
  covered_of_runs_from hV (top_valid 153) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part153
