import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 252 of 290 (202 runs). -/

namespace Collatz.Floor43.Part252

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 64, 320, 192, 448, 96, 352, 224, 304, 176, 432, 240, 496, 8, 264, 40, 296, 168, 104,
  360, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 98, 226, 482, 18, 146, 402, 82, 338, 210, 466,
  50, 306, 178, 434, 114, 370, 242, 498, 10, 266, 394, 74, 330, 42, 298, 170, 426, 106, 362, 234,
  490, 6, 262, 326, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 22, 278, 406, 86, 342, 327,
  199, 455, 39, 295, 167, 423, 231, 487, 23, 279, 407, 87, 343, 271, 143, 399, 207, 463, 111, 367]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 610, 598, 420, 0, 417, 412, 427, 0, 0, 610, 596, 820, 0, 780, 615, 611, 0, 420, 0, 406, 605,
  616, 0, 0, 406, 411, 429, 415, 0, 0, 423, 426, 630, 0, 606, 429, 0, 423, 246, 240, 0, 0, 249,
  246, 408, 0, 429, 445, 422, 0, 0, 604, 626, 422, 0, 403, 0, 418, 450, 285, 0, 242, 0, 625, 624,
  412, 0, 399, 247, 244, 0, 0, 430, 424, 789, 0, 827, 605, 618, 0, 0, 631, 624, 406, 0, 411, 411,
  431, 0, 0, 254, 256, 0, 417, 407, 610, 627, 0, 0, 413, 414, 412, 0, 421, 0, 645, 621, 432, 0,
  400, 413, 422, 0, 0, 600, 612, 788, 0, 777, 632, 618, 0, 0, 623, 618, 803, 0, 796, 418, 412, 0,
  0, 614, 622, 635, 0, 634, 777, 772, 0, 0, 792, 816, 981, 0, 981, 609, 633, 0, 0, 420, 409, 427,
  414, 0, 0, 240, 253, 428, 0, 434, 430, 0, 405, 611, 666, 0, 0, 411, 428, 245, 0, 266, 624, 612,
  0, 0, 782, 793, 404, 0, 427, 638, 645, 0, 253, 0, 248, 436, 409, 0, 0, 420, 437, 420, 0, 401,
  621, 612, 0, 0, 652, 625, 780, 0, 802, 448, 437, 0, 0, 627, 626, 409, 0, 413, 251, 241, 0, 0,
  606, 619, 423, 0, 424, 611, 614, 0, 0, 414, 415, 413, 412, 0, 0, 241, 254, 414, 0, 423, 405, 0,
  412, 413, 419, 0, 0, 611, 622, 638, 0, 620, 794, 810, 0, 0, 434, 413, 616, 0, 620, 633, 0, 639,
  411, 408, 0, 0, 603, 610, 411, 0, 430, 0, 401, 444, 259, 0, 272, 417, 423, 0, 431, 435, 0, 0,
  432, 420, 626, 0, 619, 412, 0, 413, 250, 250, 0, 243, 0, 261, 442, 416, 0]

theorem paths_eq : openPaths subDepth (top 252) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 252) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 7 11 12 14 15 16 20 22 26 28 32 35 38 44 48 52 53 56 59 64 65 68 73
  75 77 78 79 82 83 86 88 94 96 97 101 104 107 110 112 116 117 119 120 121
  124 125 126 128 129 133 134 135 137 138 139 142 143 144 146 147 148 152 154
  159 162 165 166 170 174 175 178 179 180 183 184 189 193 195 198 199 202 203
  204 206 207 211 212 215 220 221 224 226 230 232 237 240 243 247 248 249 251
  252 253 256 258 260 261 263 265 269 272 275 279 282 286 288 290 293 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 252) :=
  covered_of_runs_from hV (top_valid 252) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part252
