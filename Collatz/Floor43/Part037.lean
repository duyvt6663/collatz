import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 37 of 290 (174 runs). -/

namespace Collatz.Floor43.Part037

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 68, 196, 452, 148, 404, 84, 340, 212, 468, 116, 372, 500, 28, 284, 60, 316, 444, 124,
  380, 42, 298, 170, 106, 362, 26, 282, 90, 218, 474, 58, 314, 186, 442, 122, 378, 250, 506, 6,
  262, 134, 390, 70, 326, 198, 454, 294, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 86, 342,
  214, 470, 54, 310, 374, 246, 502, 78, 334, 174, 430, 110, 366, 238, 30, 286, 158, 94, 350, 62,
  318, 190, 446, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 413, 408, 250, 0, 248, 416, 0, 419, 0, 629, 624, 416, 0, 426, 0, 405, 441, 617, 0, 600, 615,
  623, 0, 0, 431, 427, 639, 0, 604, 807, 800, 0, 617, 0, 636, 424, 402, 0, 408, 0, 417, 0, 429,
  409, 258, 0, 243, 607, 614, 0, 0, 425, 415, 402, 435, 0, 0, 248, 237, 422, 0, 411, 405, 414, 0,
  0, 611, 623, 429, 0, 432, 0, 416, 451, 255, 0, 245, 412, 0, 427, 266, 250, 0, 416, 413, 0, 597,
  0, 647, 406, 416, 0, 0, 854, 788, 613, 0, 636, 611, 633, 0, 0, 409, 448, 250, 0, 243, 443, 420,
  0, 0, 427, 453, 606, 0, 608, 813, 765, 0, 0, 980, 975, 781, 0, 791, 610, 622, 0, 0, 790, 807,
  646, 0, 597, 646, 611, 0, 0, 434, 460, 426, 426, 0, 0, 432, 443, 614, 0, 606, 595, 649, 0, 0,
  408, 438, 606, 0, 608, 839, 797, 0, 0, 433, 432, 614, 0, 597, 442, 421, 0, 0, 265, 243, 640, 0,
  612, 789, 788, 0, 0, 423, 405, 617, 0, 621, 261, 259, 0, 0, 427, 417, 423, 0, 434, 410, 416, 0,
  0, 603, 620, 247, 234, 0, 0, 407, 428, 414, 442, 0, 0, 272, 241, 419, 0, 411, 617, 627, 0, 0,
  416, 428, 401, 424, 0, 0, 613, 616, 411, 0, 403, 0, 415, 417, 247, 0, 245, 626, 0, 620, 432, 418,
  0, 0, 254, 240, 412, 0, 424, 779, 826, 0, 0, 608, 646, 630, 0, 622, 399, 412, 0]

theorem paths_eq : openPaths subDepth (top 37) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 37) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 17 20 21 22 26 29 30 31 33 35 37 41 44 48 49 53 55 60 63 67
  68 71 74 78 82 87 89 91 94 95 96 98 99 100 104 108 112 114 116 117 118 121
  122 123 125 126 127 130 131 132 134 135 136 140 142 146 149 150 151 155 158
  159 160 163 165 167 169 174 176 177 178 181 183 185 190 192 195 199 200 205
  207 212 216 217 221 223 227 230 233 237 239 241 246 249 250 253 254 255 257
  259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 37) :=
  covered_of_runs_from hV (top_valid 37) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part037
