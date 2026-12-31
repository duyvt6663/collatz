import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 122 of 290 (174 runs). -/

namespace Collatz.Floor43.Part122

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 80, 336, 240, 496, 72, 328, 200, 40, 296, 168, 424, 104, 360, 280, 152, 408, 216,
  472, 130, 386, 66, 322, 450, 34, 290, 18, 274, 146, 402, 82, 338, 210, 466, 50, 306, 370, 242,
  498, 10, 266, 74, 202, 458, 42, 298, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346,
  218, 474, 58, 314, 186, 442, 122, 378, 506, 14, 270, 142, 398, 78, 334, 206, 462, 302, 174, 430,
  238, 494, 62, 318, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 418, 432, 600, 0, 654, 412, 406, 0, 439, 0, 409, 272, 248, 0, 424, 409, 0, 0, 253, 294, 414,
  425, 0, 0, 627, 612, 434, 0, 424, 0, 409, 417, 612, 0, 604, 794, 784, 0, 0, 652, 645, 614, 0,
  618, 416, 436, 0, 0, 421, 415, 421, 0, 437, 625, 601, 0, 399, 441, 0, 0, 264, 234, 0, 246, 256,
  438, 0, 455, 587, 625, 0, 0, 406, 421, 414, 424, 0, 0, 428, 421, 246, 0, 242, 412, 420, 0, 0,
  622, 618, 404, 0, 421, 267, 248, 0, 0, 607, 620, 784, 0, 790, 407, 416, 0, 0, 607, 622, 244, 0,
  240, 444, 436, 0, 0, 413, 413, 432, 0, 413, 609, 629, 0, 0, 435, 412, 246, 0, 248, 414, 0, 406,
  0, 610, 650, 438, 0, 437, 792, 793, 0, 0, 632, 638, 626, 0, 624, 409, 408, 0, 0, 247, 241, 410,
  0, 429, 410, 430, 0, 0, 615, 613, 617, 0, 608, 798, 811, 0, 0, 414, 448, 617, 0, 631, 599, 636,
  0, 0, 806, 818, 816, 0, 786, 985, 958, 0, 0, 448, 437, 617, 0, 611, 798, 851, 0, 0, 627, 615,
  617, 0, 610, 420, 425, 0, 411, 0, 425, 644, 0, 649, 810, 786, 0, 0, 424, 417, 648, 0, 619, 419,
  445, 0, 0, 251, 288, 646, 0, 604, 412, 437, 0, 415, 0, 415, 412, 416, 0, 0, 612, 630, 0, 406,
  416, 251, 0, 260, 241, 0, 254, 403, 419, 0, 0, 400, 421, 415, 0, 436, 627, 636, 0]

theorem paths_eq : openPaths subDepth (top 122) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 122) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 11 15 20 25 26 29 32 35 36 37 40 41 42 44 46 50 53 55 58 64 68 70
  74 76 80 84 88 89 92 97 98 99 101 102 106 107 111 115 117 120 121 125 129
  133 134 137 138 139 142 143 144 146 148 153 156 160 161 162 164 165 166 169
  171 173 174 175 178 179 180 182 183 184 187 189 191 192 193 196 197 198 200
  202 206 209 210 211 214 216 218 220 225 227 229 233 235 239 242 246 250 254
  257 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 122) :=
  covered_of_runs_from hV (top_valid 122) paths_eq (by decide) (by decide)
    (fun i hi => a106 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part122
