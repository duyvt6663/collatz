import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 59 of 290 (202 runs). -/

namespace Collatz.Floor43.Part059

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  70, 198, 454, 38, 294, 166, 422, 230, 486, 22, 278, 150, 86, 342, 14, 142, 398, 206, 462, 110,
  366, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 353, 225, 481, 273, 145, 401, 81, 337, 209,
  465, 49, 305, 177, 433, 113, 369, 241, 497, 9, 265, 137, 73, 329, 41, 297, 169, 425, 105, 361,
  233, 489, 5, 261, 69, 197, 453, 37, 293, 165, 421, 101, 357, 229, 485, 21, 277, 149, 85, 341, 7,
  263, 39, 295, 423, 103, 359, 47, 175, 431, 239, 495, 95, 351, 479, 63, 319, 191, 447, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 409, 409, 613, 610, 0, 0, 430, 426, 781, 0, 806, 622, 624, 0, 0, 642, 611, 425, 0, 425, 422,
  0, 432, 610, 626, 0, 0, 432, 409, 630, 0, 595, 443, 402, 0, 444, 0, 418, 252, 247, 0, 410, 0,
  409, 0, 644, 617, 405, 0, 406, 260, 0, 240, 412, 432, 0, 415, 0, 410, 248, 256, 0, 0, 420, 413,
  597, 0, 639, 421, 404, 0, 0, 245, 249, 600, 0, 630, 788, 807, 0, 0, 402, 431, 603, 0, 624, 244,
  247, 0, 0, 417, 408, 425, 0, 418, 419, 417, 0, 0, 659, 626, 429, 414, 0, 0, 418, 441, 606, 0,
  611, 615, 614, 0, 0, 425, 434, 608, 0, 606, 775, 784, 0, 0, 774, 800, 618, 0, 640, 608, 628, 0,
  0, 439, 430, 790, 0, 793, 613, 609, 0, 0, 964, 974, 798, 0, 783, 417, 433, 0, 0, 616, 658, 416,
  0, 413, 0, 412, 433, 250, 0, 252, 607, 0, 587, 424, 422, 0, 0, 254, 238, 413, 0, 444, 810, 797,
  0, 0, 609, 617, 628, 0, 632, 427, 425, 0, 457, 0, 423, 241, 270, 0, 422, 416, 0, 610, 0, 627,
  414, 425, 0, 0, 809, 777, 626, 0, 617, 637, 596, 0, 0, 415, 405, 243, 0, 247, 460, 419, 0, 0,
  427, 400, 638, 0, 658, 432, 456, 0, 0, 627, 624, 426, 0, 413, 0, 427, 428, 232, 0, 248, 0, 419,
  416, 246, 0, 239, 625, 620, 0, 0, 407, 416, 406, 409, 0, 0, 245, 249, 419, 0, 415, 431, 0, 408,
  0, 607, 626, 433, 0, 428, 246, 0, 249, 428, 417, 0, 637, 0, 621, 425, 429, 0, 438, 0, 421, 625,
  606, 0, 0, 414, 402, 638, 0, 609, 799, 791, 0, 0, 413, 427, 642, 0, 627]

theorem paths_eq : openPaths subDepth (top 59) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 59) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 9 11 12 13 16 17 20 23 25 29 32 34 38 42 46 47 50 54 57 61 66 68
  70 75 77 78 79 82 84 86 91 93 96 100 101 103 107 110 111 112 116 119 120
  121 124 125 126 128 129 130 134 135 137 138 139 142 143 144 146 147 151 152
  155 158 162 164 166 171 174 175 178 179 180 182 184 188 192 195 197 199 202
  203 204 206 207 208 212 216 220 222 224 226 230 233 236 241 245 247 251 253
  258 261 265 266 269 273 276 278 280 284 286 290 293 294 295 298 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 59) :=
  covered_of_runs_from hV (top_valid 59) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part059
