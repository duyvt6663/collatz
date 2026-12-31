import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 158 of 290 (174 runs). -/

namespace Collatz.Floor43.Part158

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 64, 320, 192, 32, 288, 8, 264, 328, 200, 456, 152, 408, 88, 344, 216, 472, 120, 376,
  248, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 418, 98, 354, 82, 338, 178, 434, 114, 370,
  498, 10, 266, 138, 394, 74, 330, 202, 458, 42, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410,
  90, 346, 218, 474, 58, 314, 122, 250, 506, 46, 302, 430, 110, 366, 30, 286, 350, 222, 478, 62,
  318, 190, 446, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  432, 436, 0, 0, 259, 250, 408, 0, 406, 607, 649, 0, 0, 446, 428, 248, 247, 0, 0, 417, 422, 255,
  243, 0, 0, 413, 441, 430, 0, 415, 424, 421, 0, 0, 638, 603, 629, 588, 0, 0, 406, 422, 427, 0,
  419, 623, 639, 0, 0, 786, 792, 652, 0, 630, 0, 410, 434, 625, 0, 606, 423, 414, 0, 632, 614, 0,
  0, 423, 463, 637, 0, 618, 781, 778, 0, 0, 412, 426, 655, 0, 607, 455, 423, 0, 0, 238, 244, 606,
  0, 662, 413, 435, 0, 394, 0, 415, 244, 240, 0, 0, 409, 409, 427, 0, 422, 251, 245, 0, 261, 0,
  243, 411, 449, 0, 0, 664, 614, 413, 0, 423, 0, 433, 412, 1009, 0, 959, 786, 818, 0, 0, 635, 619,
  792, 0, 785, 626, 603, 0, 0, 830, 771, 423, 0, 408, 661, 614, 0, 0, 419, 409, 661, 629, 0, 0,
  422, 421, 407, 0, 422, 633, 631, 0, 0, 776, 788, 635, 0, 612, 638, 620, 0, 0, 414, 435, 245, 0,
  256, 416, 431, 0, 0, 777, 783, 627, 0, 629, 602, 627, 0, 0, 437, 415, 409, 0, 432, 240, 242, 0,
  426, 422, 0, 612, 0, 652, 409, 403, 0, 610, 0, 631, 409, 433, 0, 421, 0, 416, 253, 248, 0, 0,
  407, 444, 0, 253, 236, 421, 0, 428, 417, 435, 0, 0, 429, 432, 612, 0, 618, 626, 615, 0, 0, 796,
  771, 418, 0, 415, 615, 616, 0, 0, 414, 417, 262, 0, 237, 636, 617, 0, 0, 420, 421]

theorem paths_eq : openPaths subDepth (top 158) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 158) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 19 22 27 30 34 35 36 37 41 44 46 49 50 51 53 56 59 61 64 68 71
  72 73 76 78 80 82 87 89 91 95 100 102 106 112 116 119 122 123 125 126 127
  130 131 132 134 135 136 139 140 141 144 145 149 151 155 158 160 163 164 165
  167 168 169 173 177 181 182 183 185 186 187 191 194 198 201 203 205 209 211
  215 220 224 228 232 234 236 237 238 241 242 243 246 247 251 255 256 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 158) :=
  covered_of_runs_from hV (top_valid 158) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part158
