import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 116 of 290 (174 runs). -/

namespace Collatz.Floor43.Part116

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  193, 449, 33, 289, 353, 225, 481, 273, 145, 401, 209, 465, 49, 305, 177, 433, 113, 369, 241, 497,
  9, 265, 137, 393, 73, 329, 201, 457, 169, 425, 105, 361, 489, 25, 281, 409, 89, 345, 217, 473,
  57, 313, 185, 441, 121, 377, 249, 505, 141, 397, 77, 333, 205, 45, 301, 173, 429, 109, 365, 237,
  493, 285, 157, 413, 221, 477, 7, 263, 71, 327, 199, 455, 103, 231, 487, 55, 311, 183, 119, 375,
  143, 399, 47, 175, 431, 239, 495]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  252, 0, 250, 416, 413, 0, 0, 269, 245, 405, 0, 434, 410, 430, 0, 0, 426, 415, 619, 0, 626, 0,
  417, 411, 424, 0, 418, 602, 614, 0, 425, 417, 0, 0, 264, 250, 416, 0, 410, 263, 239, 0, 0, 602,
  633, 419, 0, 408, 412, 423, 0, 0, 614, 621, 814, 0, 775, 605, 620, 0, 0, 244, 246, 403, 0, 407,
  405, 424, 0, 0, 617, 628, 603, 0, 608, 407, 415, 0, 0, 716, 631, 785, 0, 786, 241, 0, 248, 408,
  431, 0, 0, 619, 603, 415, 0, 420, 0, 439, 405, 615, 0, 606, 443, 423, 0, 421, 0, 426, 783, 792,
  0, 0, 617, 642, 618, 0, 621, 414, 402, 0, 0, 427, 419, 609, 0, 623, 788, 779, 0, 0, 605, 649,
  800, 0, 800, 982, 963, 0, 0, 839, 819, 618, 0, 605, 0, 423, 440, 243, 0, 248, 418, 423, 0, 0,
  595, 630, 411, 0, 422, 0, 412, 430, 605, 0, 611, 776, 788, 0, 0, 654, 669, 627, 0, 656, 403, 419,
  0, 0, 251, 242, 433, 0, 426, 0, 425, 411, 409, 0, 408, 614, 622, 0, 421, 449, 0, 0, 252, 235,
  612, 0, 616, 439, 424, 0, 786, 831, 0, 0, 616, 624, 617, 0, 615, 415, 410, 0, 416, 0, 419, 0,
  645, 619, 420, 0, 408, 418, 0, 402, 623, 637, 0, 0, 416, 412, 438, 421, 0, 0, 254, 232, 417, 445,
  0, 0, 241, 252, 418, 415, 0, 621, 0, 621, 425, 441, 0, 251, 250, 0, 0, 412, 431]

theorem paths_eq : openPaths subDepth (top 116) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 116) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 12 16 18 20 23 26 28 31 36 40 44 47 49 53 54 56 57 58 63 66 70 71 72
  74 76 80 81 83 86 91 92 95 98 101 103 107 108 109 112 113 114 116 118 122
  125 126 127 130 131 132 134 135 136 139 140 141 143 146 150 154 155 158 161
  164 165 166 169 170 171 173 175 180 184 186 189 190 193 198 200 202 204 205
  208 209 210 212 214 218 221 224 227 229 233 235 240 245 249 251 253 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 116) :=
  covered_of_runs_from hV (top_valid 116) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part116
