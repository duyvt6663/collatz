import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 51 of 290 (174 runs). -/

namespace Collatz.Floor43.Part051

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 321, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 273, 401, 81, 337, 5, 261, 389,
  69, 325, 37, 293, 165, 421, 101, 357, 229, 485, 149, 405, 85, 341, 469, 53, 309, 13, 141, 397,
  77, 333, 205, 461, 45, 301, 173, 429, 109, 365, 237, 493, 29, 285, 93, 221, 477, 61, 317, 189,
  445, 125, 381, 253, 509, 3, 259, 35, 291, 163, 99, 355, 299, 171, 427, 235, 491, 91, 347, 219,
  59, 315, 187, 443, 123, 379]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  256, 261, 0, 0, 417, 418, 444, 0, 405, 405, 426, 0, 0, 613, 619, 606, 0, 619, 796, 779, 0, 0,
  407, 411, 631, 0, 614, 406, 425, 0, 0, 248, 261, 633, 0, 618, 416, 418, 0, 0, 617, 613, 425, 0,
  409, 0, 419, 420, 249, 0, 243, 409, 404, 0, 0, 632, 650, 420, 0, 424, 0, 436, 412, 240, 0, 266,
  422, 428, 0, 419, 416, 0, 0, 635, 615, 417, 0, 467, 244, 240, 0, 0, 619, 617, 823, 0, 790, 440,
  411, 0, 0, 628, 603, 0, 256, 236, 445, 0, 417, 628, 627, 0, 0, 421, 436, 421, 421, 0, 0, 417,
  415, 279, 0, 248, 409, 425, 0, 662, 0, 648, 424, 411, 0, 0, 416, 415, 631, 0, 605, 784, 816, 0,
  0, 617, 615, 632, 0, 650, 783, 806, 0, 0, 434, 424, 622, 0, 617, 602, 636, 0, 0, 800, 792, 778,
  0, 784, 971, 980, 0, 0, 442, 427, 254, 0, 275, 411, 0, 412, 0, 664, 611, 422, 0, 419, 789, 788,
  0, 0, 602, 638, 595, 0, 636, 414, 414, 0, 0, 254, 250, 423, 0, 405, 423, 410, 0, 0, 611, 603,
  249, 0, 246, 407, 410, 0, 0, 425, 423, 656, 0, 609, 427, 424, 0, 409, 0, 418, 251, 260, 0, 0,
  414, 409, 443, 0, 415, 617, 609, 0, 432, 432, 0, 0, 243, 240, 418, 404, 0, 0, 617, 600, 422, 0,
  418, 0, 424, 416, 613, 0, 613, 801, 792, 0, 0, 646, 606, 618, 0, 636, 414, 432, 0]

theorem paths_eq : openPaths subDepth (top 51) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 51) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 10 14 15 17 18 19 22 24 26 28 33 35 37 41 44 47 51 55 56 59 62 66 69
  73 74 77 82 83 84 86 87 91 92 96 99 100 104 106 110 114 117 119 121 125 128
  129 130 133 134 135 137 138 139 142 144 146 147 148 151 152 153 155 156 157
  160 164 169 170 173 174 175 178 179 180 182 184 189 192 196 197 201 205 207
  209 211 215 220 222 225 226 229 234 238 239 242 245 248 249 250 253 254 255
  257 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 51) :=
  covered_of_runs_from hV (top_valid 51) paths_eq (by decide) (by decide)
    (fun i hi => a107 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part051
