import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 41 of 290 (202 runs). -/

namespace Collatz.Floor43.Part041

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 80, 336, 240, 496, 72, 328, 200, 40, 296, 168, 424, 104, 360, 280, 152, 408, 216,
  472, 18, 274, 146, 402, 82, 338, 210, 466, 50, 306, 370, 242, 498, 10, 266, 74, 202, 458, 42,
  298, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346, 218, 474, 58, 314, 186, 442, 122,
  378, 506, 14, 270, 142, 398, 78, 334, 206, 462, 302, 174, 430, 238, 494, 62, 318, 382, 254, 510,
  87, 343, 183, 439, 119, 375, 247, 15, 271, 143, 399, 207, 463, 303, 175, 431, 63, 319, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  433, 0, 412, 623, 632, 0, 0, 427, 411, 413, 418, 0, 0, 236, 250, 0, 418, 437, 258, 0, 249, 0,
  411, 401, 625, 0, 624, 419, 412, 0, 417, 0, 406, 635, 652, 0, 0, 791, 796, 625, 0, 624, 623, 611,
  0, 0, 408, 458, 419, 0, 428, 411, 439, 0, 0, 634, 630, 0, 418, 405, 247, 0, 256, 0, 422, 415,
  619, 0, 614, 429, 423, 0, 0, 251, 244, 608, 0, 616, 792, 781, 0, 0, 410, 409, 616, 0, 650, 242,
  241, 0, 0, 419, 417, 431, 0, 434, 407, 402, 0, 0, 608, 595, 427, 0, 439, 248, 241, 0, 440, 419,
  0, 628, 0, 614, 434, 424, 0, 0, 785, 779, 627, 0, 612, 626, 631, 0, 0, 418, 429, 246, 0, 245,
  419, 436, 0, 0, 417, 420, 601, 0, 603, 631, 618, 0, 0, 792, 821, 409, 0, 419, 614, 605, 0, 0,
  606, 635, 788, 0, 789, 785, 791, 0, 0, 972, 992, 416, 0, 432, 634, 608, 0, 0, 788, 823, 615, 0,
  612, 609, 603, 0, 0, 406, 419, 414, 428, 0, 615, 611, 0, 0, 813, 797, 418, 0, 428, 642, 612, 0,
  0, 439, 438, 242, 0, 240, 606, 619, 0, 0, 424, 396, 418, 416, 0, 0, 417, 435, 624, 0, 632, 428,
  0, 433, 238, 245, 0, 250, 255, 0, 0, 418, 394, 415, 0, 415, 417, 400, 0, 0, 615, 653, 0, 241,
  257, 448, 0, 413, 0, 425, 416, 237, 0, 239, 423, 412, 0, 0, 598, 612, 400, 0, 423, 0, 623, 615,
  807, 0, 777, 423, 423, 0, 0, 616, 619, 0, 621, 611, 428, 0, 406, 0, 432, 407, 426, 0, 442, 617,
  624, 0, 0, 266, 245, 413, 0, 426, 423, 418, 0, 0, 425, 418, 625, 0, 597]

theorem paths_eq : openPaths subDepth (top 41) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 41) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 10 16 20 24 26 28 32 34 37 38 39 41 42 43 47 50 52 56 59 64 66 68
  70 75 77 78 79 82 84 86 91 93 96 100 101 104 108 111 113 115 118 119 120
  122 123 124 128 132 136 138 140 141 142 145 146 147 150 151 154 155 156 158
  159 160 163 164 165 168 169 172 173 174 176 177 178 182 184 187 190 191 192
  195 196 200 204 205 209 211 215 218 221 225 230 233 235 239 243 247 251 256
  257 260 263 264 266 267 271 272 274 275 278 281 284 286 291 294 298 300 302
  303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 41) :=
  covered_of_runs_from hV (top_valid 41) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part041
