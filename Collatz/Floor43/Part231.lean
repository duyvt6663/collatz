import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 231 of 290 (202 runs). -/

namespace Collatz.Floor43.Part231

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  208, 464, 48, 304, 368, 240, 496, 8, 264, 136, 392, 72, 328, 40, 296, 424, 184, 440, 120, 376,
  504, 18, 274, 82, 210, 466, 50, 306, 178, 434, 114, 370, 242, 498, 10, 266, 138, 394, 74, 330,
  202, 458, 298, 170, 426, 234, 490, 26, 282, 154, 410, 90, 346, 218, 58, 314, 186, 442, 122, 378,
  250, 506, 14, 142, 398, 206, 462, 46, 302, 174, 430, 110, 366, 238, 494, 30, 286, 94, 222, 478,
  151, 407, 87, 343, 471, 55, 311, 15, 143, 399, 175, 431, 111, 367, 239, 495, 31, 287, 95, 223,
  479]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  260, 252, 0, 0, 415, 414, 240, 0, 265, 433, 420, 0, 0, 431, 412, 411, 0, 433, 610, 614, 0, 0,
  637, 669, 414, 0, 407, 622, 611, 0, 0, 795, 794, 409, 0, 411, 599, 611, 0, 622, 621, 0, 0, 435,
  432, 413, 422, 0, 244, 243, 0, 0, 426, 419, 608, 0, 600, 413, 417, 0, 422, 0, 450, 423, 0, 424,
  252, 248, 0, 406, 414, 0, 601, 0, 625, 450, 420, 0, 0, 795, 821, 612, 0, 634, 625, 628, 0, 0,
  422, 436, 245, 0, 234, 426, 422, 0, 0, 419, 406, 624, 0, 620, 627, 639, 0, 0, 811, 787, 434, 0,
  437, 611, 604, 0, 0, 414, 409, 241, 0, 244, 621, 608, 0, 0, 414, 416, 435, 414, 0, 0, 421, 412,
  604, 0, 617, 419, 0, 404, 251, 255, 0, 0, 619, 613, 416, 0, 448, 600, 640, 0, 0, 795, 807, 435,
  0, 415, 633, 617, 0, 0, 424, 427, 785, 795, 0, 0, 610, 604, 965, 0, 956, 804, 807, 0, 0, 621,
  618, 424, 0, 418, 634, 631, 0, 0, 781, 789, 0, 432, 417, 595, 618, 0, 0, 405, 426, 0, 243, 254,
  419, 0, 410, 251, 240, 0, 0, 426, 410, 431, 0, 429, 624, 610, 0, 0, 609, 623, 444, 0, 417, 625,
  616, 0, 0, 853, 807, 409, 0, 432, 265, 250, 0, 417, 423, 0, 626, 0, 634, 419, 407, 0, 247, 246,
  0, 0, 453, 423, 607, 0, 610, 417, 427, 0, 444, 0, 413, 441, 409, 0, 0, 242, 256, 411, 0, 408, 0,
  631, 646, 426, 0, 420, 414, 436, 0, 0, 607, 629, 618, 0, 628, 416, 414, 0, 0, 600, 638, 777, 0,
  768, 420, 404, 0, 0, 256, 252, 0, 429, 415, 619, 619, 0, 0, 428, 434]

theorem paths_eq : openPaths subDepth (top 231) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 231) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 13 15 18 19 22 23 26 28 31 32 33 36 37 39 40 44 46 52 54 56 58 62 65
  69 72 74 76 79 80 81 83 84 85 89 93 97 99 101 102 103 106 107 108 111 112
  116 120 121 125 127 131 134 137 142 143 146 148 151 152 153 156 157 161 162
  163 166 167 168 170 171 172 175 176 179 181 184 185 187 189 190 194 198 202
  207 210 211 214 215 218 220 223 224 225 229 234 236 238 244 246 248 250 254
  256 261 265 266 269 271 275 276 278 280 284 285 287 288 293 297 298 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 231) :=
  covered_of_runs_from hV (top_valid 231) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part231
