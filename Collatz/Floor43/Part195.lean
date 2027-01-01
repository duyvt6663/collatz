import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 195 of 290 (174 runs). -/

namespace Collatz.Floor43.Part195

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 132, 36, 292, 100, 356, 228, 484, 148, 404, 84, 340, 212, 12, 268, 76, 204, 460, 172,
  428, 10, 266, 138, 394, 74, 330, 202, 458, 170, 426, 106, 362, 234, 314, 186, 442, 250, 506, 6,
  134, 390, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 86, 342, 214, 470,
  54, 310, 438, 118, 374, 246, 502, 14, 270, 142, 398, 78, 334, 206, 462, 302, 174, 430, 238, 494,
  222, 478, 62, 318, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  414, 417, 0, 0, 634, 610, 440, 0, 417, 607, 0, 646, 438, 425, 0, 829, 766, 0, 0, 616, 634, 624,
  0, 614, 430, 446, 0, 467, 411, 0, 0, 241, 251, 427, 0, 415, 625, 627, 0, 0, 407, 411, 431, 0,
  429, 240, 258, 0, 419, 421, 0, 616, 0, 615, 430, 418, 0, 412, 440, 0, 0, 261, 254, 418, 426, 0,
  0, 239, 247, 596, 0, 632, 425, 414, 0, 0, 413, 409, 607, 0, 617, 792, 775, 0, 0, 609, 615, 0,
  426, 431, 240, 0, 259, 426, 436, 0, 0, 611, 612, 421, 0, 397, 0, 403, 412, 462, 0, 422, 602, 644,
  0, 432, 422, 0, 0, 286, 248, 418, 0, 404, 0, 610, 639, 412, 0, 447, 246, 0, 248, 456, 437, 0, 0,
  241, 251, 416, 0, 418, 431, 417, 0, 0, 617, 646, 616, 0, 613, 419, 423, 0, 0, 606, 625, 815, 0,
  799, 638, 618, 0, 0, 767, 783, 785, 0, 792, 966, 990, 0, 0, 400, 436, 616, 0, 623, 787, 781, 0,
  0, 615, 625, 624, 0, 610, 434, 427, 0, 429, 0, 421, 785, 794, 0, 0, 591, 630, 638, 0, 646, 409,
  425, 0, 0, 611, 671, 816, 0, 794, 423, 422, 0, 0, 659, 631, 405, 0, 433, 252, 256, 0, 0, 621,
  609, 430, 0, 413, 0, 426, 437, 430, 0, 415, 635, 606, 0, 419, 413, 0, 0, 258, 258, 244, 0, 259,
  447, 404, 0, 0, 245, 254, 433, 0, 416, 431, 419, 0, 0, 422, 417, 597, 0, 625]

theorem paths_eq : openPaths subDepth (top 195) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 195) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 11 13 15 16 19 20 21 23 25 28 33 36 37 41 44 48 51 53 55 58 63 68
  71 73 77 80 81 82 85 86 89 93 97 98 101 104 107 109 112 117 121 122 125 129
  134 138 142 143 144 146 148 152 153 155 156 157 160 161 162 164 165 166 169
  171 173 174 175 178 179 180 182 184 188 189 190 193 194 195 197 199 203 204
  206 207 211 212 215 220 221 224 227 230 232 235 240 244 249 252 256 258 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 195) :=
  covered_of_runs_from hV (top_valid 195) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part195
