import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 263 of 290 (202 runs). -/

namespace Collatz.Floor43.Part263

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  132, 388, 292, 164, 420, 228, 484, 44, 300, 428, 108, 364, 348, 220, 476, 60, 316, 188, 444, 252,
  508, 130, 386, 66, 322, 450, 34, 290, 162, 418, 98, 354, 226, 482, 18, 146, 402, 210, 466, 6,
  134, 390, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 14, 270, 142, 78, 334, 206, 462, 46,
  302, 174, 430, 110, 366, 238, 494, 158, 414, 94, 350, 222, 62, 318, 190, 446, 126, 382, 254, 510,
  67, 323, 451, 35, 291, 163, 419, 99, 355, 19, 147, 403, 211, 467, 11, 267, 395, 75, 331, 235, 491]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 253, 245, 414, 0, 420, 410, 0, 415, 409, 417, 0, 0, 618, 633, 0, 431, 416, 277, 0, 254, 605,
  620, 0, 0, 427, 426, 405, 414, 0, 0, 244, 252, 410, 0, 421, 0, 425, 422, 411, 0, 421, 621, 625,
  0, 0, 641, 617, 822, 0, 798, 406, 439, 0, 0, 619, 633, 0, 631, 640, 436, 0, 416, 248, 0, 249,
  417, 420, 0, 0, 650, 623, 417, 0, 430, 0, 424, 446, 635, 0, 610, 407, 432, 0, 0, 625, 628, 775,
  0, 799, 410, 439, 0, 0, 596, 618, 415, 0, 411, 238, 256, 0, 0, 406, 416, 614, 625, 0, 0, 414,
  416, 0, 241, 259, 469, 0, 415, 0, 429, 405, 637, 675, 0, 0, 424, 404, 0, 248, 249, 432, 0, 410,
  243, 254, 0, 0, 414, 411, 420, 0, 426, 683, 615, 0, 0, 642, 627, 411, 0, 435, 610, 639, 0, 0,
  806, 797, 419, 420, 0, 0, 618, 604, 413, 0, 427, 0, 621, 604, 810, 0, 787, 439, 406, 0, 0, 601,
  625, 611, 0, 627, 427, 456, 0, 0, 603, 631, 813, 0, 780, 939, 977, 0, 0, 800, 792, 628, 0, 608,
  798, 786, 0, 417, 418, 0, 0, 243, 242, 416, 0, 414, 615, 623, 0, 0, 447, 440, 442, 438, 0, 0,
  625, 625, 785, 0, 792, 650, 642, 0, 0, 625, 614, 436, 0, 414, 254, 274, 0, 0, 406, 412, 615, 0,
  627, 427, 427, 0, 423, 0, 424, 618, 627, 0, 0, 418, 409, 642, 0, 612, 772, 783, 0, 0, 442, 413,
  649, 0, 645, 424, 0, 417, 0, 638, 619, 430, 0, 406, 259, 0, 249, 419, 421, 0, 617, 614, 0, 0,
  432, 451, 425, 412, 0, 0, 251, 247, 428, 0, 403, 246, 0, 257, 449, 425, 0]

theorem paths_eq : openPaths subDepth (top 263) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 263) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 17 21 22 26 28 33 37 39 42 43 46 47 48 50 51 55 56 58 59 62 66
  70 71 74 77 80 82 86 87 89 90 94 95 98 103 105 106 110 114 118 120 121 125
  129 133 138 141 142 145 146 149 151 154 155 156 160 161 164 167 168 170 171
  175 176 177 179 181 185 186 188 189 190 193 194 195 197 198 199 201 206 210
  211 215 217 221 222 224 225 226 229 230 233 238 240 242 244 248 250 254 257
  258 259 262 264 266 269 272 275 279 282 283 287 289 294 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 263) :=
  covered_of_runs_from hV (top_valid 263) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part263
