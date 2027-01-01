import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 217 of 290 (174 runs). -/

namespace Collatz.Floor43.Part217

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 336, 208, 464, 176, 432, 8, 264, 392, 40, 296, 104, 360, 232, 488, 152, 408, 88, 344,
  472, 2, 258, 130, 66, 322, 226, 482, 18, 274, 146, 402, 82, 338, 210, 466, 50, 178, 434, 242,
  498, 266, 138, 394, 202, 458, 42, 298, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346,
  218, 474, 58, 314, 186, 122, 378, 250, 506, 14, 270, 142, 398, 78, 334, 206, 462, 174, 430, 110,
  366, 494, 62, 190, 446, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  238, 248, 0, 0, 410, 427, 446, 0, 421, 446, 427, 0, 0, 637, 622, 0, 243, 241, 420, 0, 420, 0,
  649, 636, 437, 0, 436, 0, 407, 419, 404, 411, 0, 0, 634, 645, 0, 619, 623, 776, 0, 781, 421, 433,
  0, 0, 638, 633, 0, 243, 267, 421, 0, 428, 614, 617, 0, 0, 420, 431, 426, 414, 0, 0, 414, 417,
  643, 0, 614, 414, 441, 0, 431, 0, 408, 245, 251, 0, 411, 430, 0, 0, 238, 236, 779, 0, 807, 641,
  613, 0, 0, 602, 614, 412, 0, 431, 251, 253, 0, 0, 418, 434, 414, 0, 416, 621, 603, 0, 0, 434,
  409, 643, 634, 0, 0, 425, 431, 0, 260, 240, 424, 0, 422, 0, 428, 420, 449, 0, 404, 604, 631, 0,
  440, 412, 0, 0, 244, 242, 440, 0, 426, 261, 240, 0, 0, 623, 658, 431, 0, 433, 425, 415, 0, 0,
  640, 637, 784, 0, 811, 625, 606, 0, 0, 780, 772, 626, 0, 620, 1041, 986, 0, 0, 787, 784, 608, 0,
  626, 415, 447, 0, 0, 623, 609, 782, 0, 797, 416, 414, 0, 0, 637, 619, 412, 0, 418, 0, 632, 611,
  802, 0, 813, 429, 411, 0, 0, 622, 645, 0, 252, 243, 430, 0, 426, 421, 416, 0, 0, 616, 634, 621,
  0, 612, 409, 404, 0, 0, 621, 625, 799, 0, 827, 260, 0, 240, 414, 435, 0, 0, 604, 620, 418, 0,
  412, 0, 432, 417, 0, 408, 409, 649, 622, 0, 0, 407, 451, 0, 245, 268, 409, 0, 414]

theorem paths_eq : openPaths subDepth (top 217) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 217) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 18 22 23 26 29 31 35 37 38 39 41 42 46 47 51 54 55 59 61 65 68
  70 74 78 83 86 87 88 91 92 95 100 102 105 106 110 112 116 120 124 126 129
  130 133 138 142 146 149 151 155 156 158 159 160 163 164 165 167 168 169 172
  173 174 176 178 182 183 185 186 190 191 194 197 198 200 201 205 206 210 213
  217 218 219 221 223 227 228 230 233 238 239 242 245 248 250 254 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 217) :=
  covered_of_runs_from hV (top_valid 217) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part217
