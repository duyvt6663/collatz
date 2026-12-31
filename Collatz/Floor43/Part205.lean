import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 205 of 290 (202 runs). -/

namespace Collatz.Floor43.Part205

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  194, 450, 34, 290, 98, 226, 482, 170, 426, 106, 362, 234, 26, 282, 154, 58, 314, 122, 378, 250,
  506, 169, 425, 105, 361, 233, 25, 281, 153, 89, 345, 57, 313, 185, 441, 121, 377, 249, 505, 5,
  261, 133, 389, 69, 325, 197, 453, 37, 293, 165, 421, 357, 229, 485, 21, 277, 149, 405, 85, 341,
  213, 469, 53, 309, 437, 117, 373, 157, 413, 93, 349, 221, 61, 317, 189, 445, 125, 381, 253, 509,
  3, 259, 131, 67, 323, 19, 275, 147, 403, 211, 467, 51, 179, 435, 91, 347, 187, 443, 123, 379, 507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  433, 0, 420, 247, 246, 0, 0, 432, 438, 258, 0, 245, 413, 0, 416, 0, 637, 612, 427, 0, 412, 432,
  0, 422, 241, 257, 0, 0, 436, 427, 631, 0, 610, 420, 413, 0, 421, 0, 429, 620, 603, 0, 0, 434,
  406, 0, 625, 613, 430, 0, 415, 794, 0, 786, 632, 628, 0, 0, 627, 626, 412, 0, 404, 0, 407, 431,
  241, 0, 258, 422, 418, 0, 0, 618, 630, 410, 0, 405, 0, 408, 421, 613, 0, 621, 426, 412, 0, 407,
  0, 431, 270, 260, 0, 688, 631, 0, 0, 425, 434, 273, 0, 248, 424, 464, 0, 0, 772, 789, 627, 0,
  639, 594, 611, 0, 0, 428, 409, 424, 0, 426, 602, 622, 0, 0, 788, 791, 649, 0, 605, 789, 788, 0,
  0, 948, 1016, 787, 0, 828, 629, 622, 0, 0, 807, 781, 618, 0, 597, 608, 613, 0, 0, 416, 420, 421,
  441, 0, 0, 410, 423, 608, 0, 670, 603, 642, 0, 0, 431, 416, 602, 0, 601, 804, 819, 0, 0, 418,
  404, 648, 0, 628, 420, 414, 0, 0, 253, 247, 622, 0, 630, 416, 429, 0, 421, 0, 419, 242, 238, 0,
  0, 436, 405, 0, 428, 433, 254, 0, 251, 403, 438, 0, 0, 670, 613, 418, 0, 416, 0, 423, 418, 636,
  0, 615, 784, 820, 0, 0, 643, 624, 661, 0, 613, 418, 412, 0, 0, 233, 257, 425, 0, 426, 416, 428,
  0, 0, 599, 612, 443, 0, 418, 0, 412, 443, 240, 0, 249, 0, 765, 838, 625, 0, 649, 635, 645, 0, 0,
  411, 418, 0, 417, 426, 611, 0, 610, 427, 424, 0, 619, 0, 613, 407, 431, 0, 0, 421, 410, 253, 0,
  241, 0, 246, 251, 435, 0, 415, 618, 617, 0, 0, 400, 414, 447, 416, 0]

theorem paths_eq : openPaths subDepth (top 205) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 205) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 14 17 20 23 28 30 32 34 38 40 44 47 50 51 53 54 55 58 59 62 65 69 73
  74 77 80 83 85 89 93 94 98 102 106 107 108 110 111 112 116 119 121 124 125
  126 128 129 130 133 134 135 137 138 139 142 143 144 146 147 148 152 154 158
  161 162 163 167 170 171 172 175 177 179 181 186 188 190 194 199 202 206 211
  212 215 218 221 222 223 226 227 228 230 232 237 240 244 245 248 251 256 257
  258 260 261 262 266 269 272 274 278 280 284 290 294 295 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 205) :=
  covered_of_runs_from hV (top_valid 205) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part205
