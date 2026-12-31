import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 73 of 290 (202 runs). -/

namespace Collatz.Floor43.Part073

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  260, 132, 388, 196, 452, 100, 356, 12, 268, 396, 76, 332, 28, 284, 156, 412, 220, 476, 316, 188,
  444, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 418, 98, 354, 178, 434, 114, 370, 498, 6, 262,
  134, 390, 70, 326, 198, 454, 166, 422, 102, 358, 486, 14, 270, 142, 398, 78, 334, 206, 462, 46,
  302, 174, 430, 110, 238, 494, 30, 286, 158, 414, 94, 350, 222, 478, 62, 318, 190, 126, 382, 3,
  259, 131, 387, 67, 323, 35, 291, 419, 179, 435, 115, 371, 499, 203, 459, 43, 299, 363, 235, 491]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  418, 414, 0, 0, 425, 427, 624, 0, 622, 415, 0, 426, 252, 263, 0, 242, 0, 259, 413, 418, 0, 0,
  620, 603, 402, 0, 425, 0, 426, 421, 244, 0, 256, 448, 416, 0, 597, 0, 618, 787, 784, 0, 0, 410,
  417, 603, 0, 672, 613, 0, 618, 424, 447, 0, 420, 0, 408, 431, 411, 0, 0, 620, 602, 619, 638, 0,
  0, 399, 421, 609, 0, 609, 825, 787, 0, 0, 411, 397, 624, 0, 658, 416, 412, 0, 0, 250, 262, 621,
  0, 614, 418, 411, 0, 422, 0, 411, 256, 243, 0, 0, 401, 408, 251, 0, 244, 419, 425, 0, 0, 611,
  606, 414, 0, 409, 0, 416, 421, 0, 277, 263, 430, 0, 409, 408, 427, 0, 0, 647, 639, 624, 0, 599,
  408, 436, 0, 0, 627, 627, 796, 0, 801, 243, 0, 234, 420, 419, 0, 0, 649, 603, 421, 0, 423, 0,
  417, 426, 615, 625, 0, 0, 405, 439, 610, 0, 632, 774, 776, 0, 0, 1027, 993, 810, 0, 795, 631,
  603, 0, 0, 796, 781, 625, 0, 602, 824, 785, 0, 0, 417, 411, 682, 0, 632, 419, 400, 0, 603, 0,
  625, 416, 414, 0, 0, 424, 421, 620, 0, 630, 802, 794, 0, 0, 610, 626, 621, 0, 635, 428, 463, 0,
  0, 260, 270, 416, 0, 424, 435, 438, 0, 0, 664, 604, 417, 0, 407, 0, 416, 413, 244, 0, 262, 0,
  623, 617, 412, 0, 404, 607, 687, 0, 0, 819, 790, 428, 0, 410, 613, 618, 0, 640, 607, 0, 0, 425,
  422, 417, 414, 0, 262, 252, 0, 0, 419, 435, 605, 0, 629, 427, 422, 0, 406, 0, 438, 256, 251, 0,
  0, 419, 419, 277, 0, 238, 405, 422, 0, 0, 422, 412, 423, 0, 405, 623, 607, 0]

theorem paths_eq : openPaths subDepth (top 73) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 73) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 11 15 19 23 26 29 33 36 38 39 40 43 45 47 48 50 52 56 58 62 63 64
  68 71 72 73 76 78 80 82 87 89 91 95 100 104 109 110 113 116 120 123 127 128
  129 131 133 137 138 140 143 148 149 152 155 157 161 164 165 166 169 170 171
  173 174 175 178 179 180 182 183 184 187 189 191 193 197 199 203 206 207 208
  211 212 213 215 217 222 225 229 230 233 236 241 242 245 247 250 251 252 255
  256 258 259 263 265 271 273 275 277 281 286 290 295 297 300 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 73) :=
  covered_of_runs_from hV (top_valid 73) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part073
