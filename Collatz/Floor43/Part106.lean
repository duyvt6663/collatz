import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 106 of 290 (202 runs). -/

namespace Collatz.Floor43.Part106

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 160, 96, 352, 80, 208, 464, 48, 304, 176, 432, 240, 496, 24, 152, 408, 216, 472, 120,
  376, 17, 273, 49, 305, 433, 113, 369, 137, 393, 73, 329, 201, 457, 105, 361, 489, 57, 185, 441,
  249, 505, 19, 275, 147, 83, 339, 51, 307, 179, 435, 115, 371, 243, 499, 11, 267, 139, 395, 75,
  331, 203, 459, 43, 299, 363, 235, 491, 283, 155, 411, 91, 347, 219, 475, 59, 315, 187, 443, 123,
  379, 251, 507, 15, 271, 79, 207, 463, 47, 303, 175, 431, 111, 367, 239, 495, 31, 287, 159, 95,
  351]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  429, 0, 449, 630, 597, 0, 0, 425, 408, 427, 421, 0, 0, 232, 267, 438, 0, 420, 0, 611, 608, 426,
  0, 412, 808, 780, 0, 0, 605, 618, 624, 0, 600, 421, 421, 0, 414, 413, 0, 0, 621, 624, 421, 406,
  0, 613, 0, 623, 437, 424, 0, 247, 251, 0, 0, 433, 408, 408, 420, 0, 0, 253, 240, 430, 0, 413,
  300, 253, 0, 0, 619, 647, 439, 0, 409, 0, 414, 409, 270, 0, 246, 467, 422, 0, 410, 0, 425, 605,
  641, 0, 0, 603, 654, 412, 0, 416, 607, 626, 0, 0, 809, 792, 625, 621, 0, 0, 433, 432, 426, 426,
  0, 420, 403, 0, 605, 0, 616, 424, 415, 0, 248, 240, 0, 0, 420, 426, 0, 406, 422, 616, 0, 623,
  410, 406, 0, 423, 0, 406, 262, 247, 0, 608, 609, 0, 0, 425, 415, 251, 0, 234, 427, 430, 0, 0,
  824, 809, 628, 0, 605, 655, 645, 0, 0, 423, 424, 407, 0, 405, 616, 620, 0, 0, 419, 416, 246, 0,
  245, 606, 597, 0, 0, 799, 788, 433, 0, 429, 638, 613, 0, 0, 259, 239, 423, 0, 435, 418, 417, 0,
  0, 417, 420, 620, 0, 626, 0, 419, 421, 401, 0, 428, 626, 626, 0, 0, 637, 629, 423, 0, 417, 625,
  610, 0, 0, 798, 798, 789, 0, 798, 621, 605, 0, 0, 618, 682, 407, 0, 425, 835, 770, 0, 0, 606,
  606, 961, 0, 1014, 806, 794, 0, 426, 416, 0, 0, 238, 259, 0, 458, 438, 633, 614, 0, 0, 419, 430,
  782, 0, 797, 626, 618, 0, 0, 648, 659, 416, 0, 408, 248, 252, 0, 0, 413, 410, 402, 0, 424, 626,
  620, 0, 0, 405, 419, 638, 0, 608, 426, 417, 0, 422, 0, 404, 287, 251, 0]

theorem paths_eq : openPaths subDepth (top 106) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 106) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 10 15 19 20 23 24 25 28 29 30 32 34 37 41 43 47 49 55 57 62 66 70
  71 74 77 81 84 87 88 91 92 95 97 100 101 102 103 107 109 112 116 118 124
  127 129 131 133 137 141 142 146 150 154 155 156 158 159 160 164 167 169 173
  177 178 181 182 183 186 187 192 195 199 201 203 206 209 211 214 215 218 220
  223 224 225 227 228 229 232 233 236 237 238 241 242 243 245 246 247 249 254
  258 259 263 264 266 267 268 271 272 275 280 282 285 286 290 293 295 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 106) :=
  covered_of_runs_from hV (top_valid 106) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part106
