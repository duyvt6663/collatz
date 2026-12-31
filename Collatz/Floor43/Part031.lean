import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 31 of 290 (174 runs). -/

namespace Collatz.Floor43.Part031

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  36, 292, 420, 100, 356, 340, 212, 468, 52, 308, 180, 436, 244, 500, 284, 156, 412, 220, 476, 124,
  380, 10, 138, 394, 202, 458, 26, 282, 154, 410, 90, 346, 218, 474, 58, 314, 442, 122, 378, 6,
  262, 134, 70, 326, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 150, 406, 86, 342, 214, 54,
  310, 182, 438, 118, 374, 246, 502, 14, 270, 78, 206, 462, 174, 430, 30, 286, 158, 414, 94, 350,
  222, 478, 190, 446, 126, 382, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 623, 609, 420, 0, 414, 0, 442, 425, 239, 0, 246, 417, 427, 0, 429, 0, 424, 435, 416, 0, 0,
  593, 613, 600, 0, 610, 822, 797, 0, 0, 427, 410, 613, 0, 673, 606, 0, 637, 413, 418, 0, 429, 424,
  0, 0, 433, 418, 625, 0, 647, 406, 0, 411, 234, 247, 0, 277, 0, 248, 418, 418, 0, 433, 0, 411, 0,
  623, 597, 425, 0, 439, 246, 0, 249, 419, 409, 0, 635, 611, 0, 0, 436, 473, 636, 0, 612, 777, 836,
  0, 0, 411, 434, 609, 0, 642, 433, 454, 0, 0, 252, 240, 629, 0, 620, 413, 418, 0, 414, 0, 407,
  243, 241, 0, 0, 413, 412, 0, 404, 424, 651, 0, 612, 429, 407, 0, 617, 0, 620, 789, 776, 0, 0,
  433, 415, 626, 0, 620, 615, 619, 0, 0, 410, 445, 611, 0, 618, 775, 772, 0, 0, 969, 970, 786, 0,
  781, 625, 630, 0, 0, 780, 773, 0, 425, 422, 244, 0, 259, 436, 414, 0, 0, 610, 635, 414, 0, 413,
  0, 411, 408, 609, 0, 629, 786, 774, 0, 0, 614, 623, 595, 0, 610, 421, 425, 0, 0, 261, 239, 412,
  0, 410, 425, 421, 0, 0, 244, 249, 0, 417, 416, 606, 631, 0, 0, 426, 422, 0, 405, 425, 248, 0,
  247, 0, 253, 233, 425, 0, 430, 429, 427, 0, 0, 608, 637, 656, 0, 641, 421, 424, 0, 0, 617, 622,
  769, 0, 786, 251, 0, 256, 414, 407, 0, 0, 613, 611, 429, 0, 428, 0, 428, 405]

theorem paths_eq : openPaths subDepth (top 31) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 31) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 8 12 15 18 22 23 24 26 27 28 31 33 35 36 38 40 43 47 50 53 57 61 65
  68 71 75 78 79 83 86 87 88 91 93 95 97 102 104 106 110 115 118 120 122 124
  128 129 130 133 135 137 138 139 143 146 147 148 151 152 153 155 156 157 160
  161 163 167 172 173 176 179 182 183 184 187 188 189 191 193 198 201 206 210
  211 215 218 223 227 229 233 234 236 238 242 243 245 248 253 254 257 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 31) :=
  covered_of_runs_from hV (top_valid 31) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part031
