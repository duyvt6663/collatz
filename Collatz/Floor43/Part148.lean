import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 148 of 290 (174 runs). -/

namespace Collatz.Floor43.Part148

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 65, 193, 449, 145, 401, 81, 337, 209, 465, 113, 369, 497, 25, 281, 57, 313, 441, 121,
  377, 3, 259, 131, 387, 67, 323, 195, 451, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147, 403,
  83, 339, 211, 467, 51, 307, 371, 243, 499, 75, 331, 171, 427, 107, 363, 235, 27, 283, 155, 91,
  347, 59, 315, 187, 443, 123, 379, 251, 507, 39, 295, 167, 103, 359, 23, 279, 87, 215, 471, 55,
  311, 183, 439, 119, 375, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  441, 0, 415, 246, 235, 0, 410, 416, 0, 634, 0, 625, 421, 427, 0, 425, 0, 409, 658, 638, 0, 0,
  631, 596, 411, 0, 432, 629, 598, 0, 0, 793, 791, 644, 605, 0, 0, 436, 413, 425, 426, 0, 421, 0,
  413, 282, 240, 0, 0, 619, 661, 421, 0, 427, 0, 414, 417, 241, 0, 252, 410, 419, 0, 0, 775, 786,
  981, 0, 954, 783, 829, 0, 0, 636, 620, 782, 0, 781, 624, 606, 0, 0, 622, 621, 443, 0, 427, 0,
  406, 424, 417, 0, 439, 628, 598, 0, 0, 604, 635, 417, 0, 426, 630, 596, 0, 0, 791, 780, 408, 0,
  421, 609, 607, 0, 0, 432, 424, 263, 0, 274, 635, 612, 0, 0, 768, 811, 408, 0, 430, 643, 622, 0,
  0, 240, 234, 412, 0, 412, 409, 414, 0, 0, 410, 422, 603, 0, 612, 0, 245, 253, 407, 0, 420, 0,
  399, 414, 267, 0, 243, 437, 420, 0, 0, 612, 647, 408, 0, 420, 0, 411, 427, 602, 0, 621, 425, 414,
  0, 427, 0, 410, 241, 256, 0, 611, 633, 0, 0, 406, 433, 242, 0, 259, 427, 415, 0, 0, 791, 800,
  637, 0, 616, 601, 609, 0, 0, 412, 426, 0, 404, 434, 624, 0, 607, 416, 424, 0, 425, 0, 406, 253,
  258, 0, 410, 448, 0, 0, 243, 244, 0, 423, 415, 595, 625, 0, 0, 421, 420, 807, 0, 790, 624, 625,
  0, 0, 599, 626, 401, 0, 429, 233, 252, 0, 0, 418, 408, 402, 0, 435, 622, 605, 0]

theorem paths_eq : openPaths subDepth (top 148) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 148) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 17 19 22 23 26 28 31 32 33 34 38 40 44 49 50 53 56 60 64 65 66
  68 69 70 73 74 75 77 78 79 82 83 86 89 92 94 97 98 101 103 106 107 108 111
  112 116 120 121 124 125 126 129 130 135 138 142 144 146 150 154 158 163 164
  167 170 173 175 179 183 184 188 192 196 197 198 200 201 202 206 209 212 214
  218 222 227 231 232 236 237 239 240 241 244 245 248 253 255 258 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 148) :=
  covered_of_runs_from hV (top_valid 148) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part148
