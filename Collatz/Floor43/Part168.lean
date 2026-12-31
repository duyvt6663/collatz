import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 168 of 290 (174 runs). -/

namespace Collatz.Floor43.Part168

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  144, 400, 80, 336, 464, 48, 304, 8, 136, 392, 168, 424, 104, 360, 232, 488, 24, 280, 88, 216,
  472, 258, 130, 386, 194, 450, 98, 354, 18, 274, 146, 402, 82, 338, 210, 466, 50, 306, 178, 114,
  370, 10, 266, 394, 74, 330, 42, 298, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346,
  218, 474, 314, 186, 442, 122, 378, 250, 506, 14, 270, 142, 398, 78, 334, 206, 462, 46, 302, 110,
  238, 494, 62, 318, 190, 126, 382]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  247, 247, 0, 0, 418, 423, 622, 0, 648, 404, 416, 0, 418, 0, 399, 424, 434, 0, 0, 274, 245, 463,
  0, 413, 0, 609, 620, 425, 0, 412, 413, 414, 0, 0, 623, 600, 599, 0, 598, 418, 419, 0, 0, 627,
  605, 779, 0, 803, 405, 422, 0, 0, 249, 241, 0, 406, 427, 617, 598, 0, 0, 423, 438, 419, 436, 0,
  0, 426, 423, 632, 0, 621, 411, 0, 428, 251, 257, 0, 247, 0, 248, 421, 424, 0, 432, 430, 0, 0,
  609, 627, 805, 0, 830, 608, 614, 0, 0, 625, 613, 422, 0, 415, 268, 261, 0, 0, 404, 418, 434, 0,
  448, 612, 615, 0, 0, 423, 418, 408, 426, 0, 0, 251, 252, 0, 606, 600, 415, 0, 408, 0, 425, 405,
  237, 0, 262, 408, 431, 0, 418, 431, 0, 0, 621, 649, 409, 0, 417, 253, 270, 0, 0, 627, 643, 802,
  0, 811, 445, 434, 0, 0, 608, 615, 791, 0, 775, 958, 965, 0, 0, 784, 807, 612, 0, 615, 853, 789,
  0, 0, 638, 619, 607, 0, 611, 399, 402, 0, 432, 0, 416, 446, 457, 0, 0, 617, 608, 604, 0, 615,
  413, 418, 0, 0, 678, 631, 790, 0, 795, 620, 0, 611, 412, 431, 0, 0, 243, 242, 411, 0, 418, 781,
  774, 0, 0, 626, 623, 634, 0, 659, 419, 414, 0, 0, 413, 409, 237, 0, 241, 407, 0, 405, 0, 613,
  598, 407, 0, 415, 453, 0, 438, 610, 633, 0, 0, 421, 415, 407, 420, 0, 0, 250, 245]

theorem paths_eq : openPaths subDepth (top 168) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 168) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 16 21 25 26 29 31 35 36 38 40 44 45 47 48 53 57 58 62 64 68 71
  74 78 82 85 89 90 92 93 94 97 98 101 106 108 111 112 116 118 124 125 128
  131 135 138 142 143 146 151 152 153 155 156 160 161 162 164 165 166 169 170
  171 173 174 175 178 179 180 182 184 188 190 194 195 197 199 203 204 206 207
  209 211 216 219 220 223 224 225 227 229 233 237 241 242 245 248 250 254 256
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 168) :=
  covered_of_runs_from hV (top_valid 168) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part168
