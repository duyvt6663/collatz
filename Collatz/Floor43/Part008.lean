import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 8 of 290 (174 runs). -/

namespace Collatz.Floor43.Part008

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 132, 388, 196, 452, 36, 164, 420, 52, 308, 116, 244, 500, 76, 332, 172, 428, 108, 364,
  492, 10, 266, 138, 74, 330, 42, 298, 170, 426, 106, 362, 234, 490, 154, 410, 90, 346, 218, 6,
  262, 134, 390, 70, 326, 198, 454, 38, 294, 422, 102, 358, 22, 278, 150, 406, 342, 214, 470, 54,
  310, 182, 438, 118, 374, 246, 502, 142, 398, 78, 334, 206, 46, 302, 174, 430, 110, 366, 238, 494,
  286, 158, 414, 222, 478, 126, 382]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  820, 0, 814, 614, 616, 0, 0, 628, 613, 418, 0, 424, 419, 0, 417, 606, 628, 0, 0, 413, 442, 595,
  627, 0, 0, 418, 426, 435, 0, 413, 267, 267, 0, 417, 439, 0, 611, 0, 624, 407, 456, 0, 418, 0,
  427, 248, 241, 0, 266, 0, 239, 428, 416, 0, 0, 616, 624, 439, 0, 420, 0, 427, 409, 414, 0, 418,
  616, 660, 0, 0, 430, 409, 410, 458, 0, 0, 260, 242, 0, 632, 609, 410, 0, 445, 256, 243, 0, 0,
  408, 427, 806, 0, 771, 632, 629, 0, 0, 597, 609, 409, 0, 413, 425, 0, 420, 259, 246, 0, 0, 415,
  411, 613, 0, 633, 429, 409, 0, 0, 667, 600, 429, 0, 410, 659, 645, 0, 0, 804, 838, 419, 0, 432,
  623, 638, 0, 0, 409, 421, 239, 0, 243, 604, 654, 0, 0, 422, 414, 441, 403, 0, 0, 255, 238, 449,
  0, 416, 796, 0, 795, 603, 615, 0, 0, 628, 610, 428, 0, 405, 0, 416, 411, 429, 0, 446, 603, 616,
  0, 0, 793, 788, 978, 0, 967, 797, 793, 0, 0, 627, 627, 788, 0, 794, 634, 652, 0, 0, 615, 616,
  415, 0, 430, 418, 0, 426, 256, 246, 0, 0, 422, 414, 619, 0, 647, 418, 439, 0, 407, 0, 420, 614,
  620, 0, 0, 821, 801, 636, 0, 598, 629, 621, 0, 0, 414, 416, 247, 0, 262, 413, 442, 0, 431, 0,
  415, 414, 419, 0, 0, 617, 623, 0, 410, 429, 243, 0, 260, 0, 242, 246, 397, 0, 426]

theorem paths_eq : openPaths subDepth (top 8) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 8) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 4 7 8 11 14 16 20 22 26 29 33 36 38 40 44 48 52 56 59 62 65 67 71
  73 79 80 83 88 90 92 93 94 97 98 101 104 109 111 113 115 119 122 124 127
  128 129 132 133 137 141 142 146 148 153 156 158 159 160 163 164 167 170 173
  175 178 179 180 182 183 184 187 188 189 191 192 193 196 197 200 203 208 210
  212 214 218 220 223 224 225 227 228 229 233 237 240 243 247 248 251 256 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 8) :=
  covered_of_runs_from hV (top_valid 8) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part008
