import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 109 of 290 (174 runs). -/

namespace Collatz.Floor43.Part109

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  288, 160, 416, 224, 480, 80, 336, 208, 48, 304, 176, 432, 112, 368, 24, 280, 152, 88, 344, 248,
  504, 2, 130, 386, 66, 322, 194, 450, 34, 290, 162, 418, 98, 354, 226, 482, 18, 274, 82, 210, 466,
  50, 306, 178, 434, 114, 370, 242, 498, 138, 394, 74, 330, 458, 42, 298, 26, 282, 154, 410, 90,
  346, 218, 474, 58, 314, 378, 250, 506, 6, 262, 390, 70, 326, 22, 278, 150, 406, 86, 342, 214,
  470, 310, 182, 438, 246, 502]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  411, 408, 0, 0, 423, 432, 630, 0, 603, 426, 0, 427, 246, 245, 0, 425, 0, 420, 610, 621, 0, 0,
  414, 433, 456, 420, 0, 0, 629, 634, 795, 0, 805, 608, 619, 0, 0, 610, 633, 424, 0, 420, 407, 422,
  0, 0, 612, 622, 403, 0, 449, 0, 423, 408, 251, 0, 237, 427, 0, 418, 249, 256, 0, 416, 0, 404, 0,
  611, 627, 426, 0, 407, 429, 417, 0, 0, 615, 616, 796, 0, 778, 616, 633, 0, 0, 631, 616, 808, 0,
  797, 442, 422, 0, 0, 638, 610, 602, 0, 655, 776, 778, 0, 0, 812, 807, 1025, 0, 989, 416, 402, 0,
  0, 266, 272, 0, 423, 420, 608, 632, 0, 0, 421, 436, 774, 0, 776, 637, 659, 0, 0, 620, 602, 415,
  0, 417, 252, 247, 0, 0, 438, 423, 425, 0, 409, 658, 642, 0, 251, 245, 0, 0, 436, 414, 644, 0,
  618, 405, 407, 0, 433, 0, 413, 418, 417, 0, 0, 256, 253, 413, 0, 422, 597, 599, 0, 0, 445, 411,
  254, 0, 240, 644, 589, 0, 0, 818, 777, 423, 0, 424, 627, 594, 0, 0, 265, 252, 416, 0, 427, 412,
  402, 0, 0, 415, 422, 653, 0, 616, 627, 605, 0, 0, 415, 409, 416, 422, 0, 0, 249, 239, 439, 0,
  446, 0, 630, 622, 804, 0, 813, 415, 408, 0, 0, 611, 609, 437, 0, 424, 258, 240, 0, 0, 618, 619,
  430, 0, 438, 0, 427, 426, 427, 0, 421, 609, 606, 0, 411, 431, 0, 0, 255, 256]

theorem paths_eq : openPaths subDepth (top 109) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 109) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 11 15 18 19 23 25 29 30 32 33 34 37 38 41 43 47 50 53 57 61 67 68
  71 73 77 78 80 81 82 85 86 87 89 90 94 95 96 98 99 100 103 104 105 107 108
  113 117 118 122 123 125 126 127 130 131 134 139 141 144 145 151 153 155 157
  161 163 168 171 172 176 180 181 184 185 186 189 190 195 198 202 204 206 207
  208 212 214 219 223 224 225 227 228 232 233 236 241 242 245 248 251 253 256
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 109) :=
  covered_of_runs_from hV (top_valid 109) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part109
