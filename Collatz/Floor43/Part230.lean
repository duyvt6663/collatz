import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 230 of 290 (202 runs). -/

namespace Collatz.Floor43.Part230

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 324, 196, 452, 148, 404, 84, 340, 212, 468, 116, 372, 244, 28, 284, 60, 316, 188, 124,
  380, 42, 298, 426, 106, 362, 26, 282, 346, 218, 474, 58, 314, 186, 442, 122, 378, 250, 506, 6,
  262, 134, 390, 70, 326, 198, 454, 38, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 86, 342,
  214, 470, 54, 310, 118, 246, 502, 30, 286, 414, 94, 350, 62, 318, 190, 446, 126, 382, 254, 510,
  131, 387, 291, 163, 419, 227, 483, 43, 299, 427, 107, 363, 347, 219, 475, 59, 315, 187, 443, 251,
  507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  256, 0, 256, 432, 422, 0, 0, 420, 460, 414, 0, 411, 631, 628, 0, 631, 0, 614, 412, 427, 0, 0,
  423, 428, 655, 0, 647, 793, 781, 0, 0, 613, 625, 425, 434, 0, 0, 610, 615, 426, 0, 439, 260, 0,
  248, 424, 445, 0, 0, 421, 415, 616, 0, 626, 424, 415, 0, 417, 0, 419, 242, 256, 0, 0, 626, 619,
  411, 0, 415, 0, 415, 424, 246, 0, 248, 445, 429, 0, 256, 245, 0, 0, 414, 437, 424, 0, 410, 408,
  432, 0, 0, 665, 621, 624, 0, 609, 791, 767, 0, 0, 409, 415, 621, 0, 636, 403, 444, 0, 0, 254,
  236, 614, 0, 643, 419, 434, 0, 0, 973, 965, 817, 0, 825, 622, 605, 0, 0, 785, 782, 640, 0, 616,
  780, 793, 0, 0, 437, 429, 619, 0, 619, 406, 407, 0, 614, 0, 625, 420, 422, 0, 0, 423, 409, 642,
  0, 624, 781, 792, 0, 0, 619, 624, 620, 0, 617, 409, 418, 0, 0, 246, 260, 435, 0, 433, 798, 809,
  0, 0, 627, 622, 607, 0, 627, 412, 424, 0, 0, 406, 416, 236, 0, 255, 425, 0, 437, 0, 663, 673,
  414, 0, 415, 0, 597, 651, 431, 0, 428, 0, 417, 404, 253, 0, 248, 443, 415, 0, 406, 419, 0, 0,
  597, 603, 430, 0, 426, 245, 265, 0, 0, 606, 611, 787, 0, 792, 414, 416, 0, 0, 649, 603, 242, 241,
  0, 0, 426, 415, 0, 427, 444, 429, 0, 444, 642, 617, 0, 423, 473, 0, 0, 239, 243, 611, 0, 614,
  419, 418, 0, 415, 0, 413, 257, 260, 0, 0, 409, 417, 409, 441, 0, 0, 410, 456, 608, 0, 613, 623,
  623, 0, 0, 788, 766, 426, 0, 427, 643, 608, 0, 610, 630, 0, 0, 423, 415]

theorem paths_eq : openPaths subDepth (top 230) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 230) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 13 15 17 19 23 26 27 28 31 32 34 38 41 45 49 51 53 55 59 64 65 68
  71 75 79 84 87 91 92 93 95 96 97 100 102 104 106 111 113 115 118 119 120
  122 123 124 127 128 129 131 132 133 136 138 140 142 146 148 152 155 156 157
  160 161 162 164 166 171 174 175 178 179 180 182 184 188 192 196 197 200 203
  206 209 213 216 220 221 224 229 230 231 233 234 238 239 244 247 249 252 253
  256 261 263 265 269 274 276 280 282 284 285 286 289 290 291 294 295 297 298
  302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 230) :=
  covered_of_runs_from hV (top_valid 230) paths_eq (by decide) (by decide)
    (fun i hi => a124 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part230
