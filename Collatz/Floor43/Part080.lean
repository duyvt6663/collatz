import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 80 of 290 (202 runs). -/

namespace Collatz.Floor43.Part080

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 384, 64, 320, 32, 288, 160, 416, 96, 352, 224, 480, 144, 400, 80, 336, 464, 132, 388, 68,
  324, 452, 36, 292, 164, 420, 100, 356, 228, 484, 12, 268, 140, 396, 76, 204, 460, 44, 300, 172,
  428, 108, 364, 236, 492, 28, 284, 156, 92, 348, 60, 316, 188, 444, 124, 380, 252, 508, 66, 322,
  162, 418, 98, 354, 226, 42, 298, 362, 234, 490, 282, 154, 410, 186, 442, 122, 378, 250, 506, 1,
  257, 385, 33, 289, 97, 353, 225, 481, 145, 401, 81, 337, 465, 9, 265, 329, 201, 457, 169, 425]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  612, 0, 625, 443, 445, 0, 422, 0, 446, 246, 257, 0, 0, 429, 414, 0, 412, 419, 610, 0, 596, 417,
  413, 0, 0, 254, 239, 642, 0, 602, 784, 793, 0, 0, 411, 415, 598, 0, 650, 236, 0, 242, 429, 422,
  0, 0, 625, 627, 418, 0, 412, 0, 410, 430, 243, 0, 254, 424, 412, 0, 0, 603, 626, 430, 0, 424, 0,
  443, 452, 617, 0, 630, 427, 407, 0, 0, 611, 604, 787, 0, 783, 418, 413, 0, 0, 609, 615, 434, 0,
  411, 249, 247, 0, 628, 0, 613, 794, 779, 0, 0, 419, 412, 615, 0, 607, 409, 433, 0, 608, 0, 651,
  436, 428, 0, 0, 990, 966, 791, 0, 785, 623, 605, 0, 0, 807, 780, 608, 0, 637, 791, 760, 0, 0,
  420, 426, 607, 0, 613, 424, 412, 0, 0, 604, 643, 416, 0, 431, 0, 425, 431, 235, 0, 253, 614, 0,
  626, 407, 412, 0, 0, 240, 254, 421, 0, 416, 792, 786, 0, 0, 629, 614, 638, 0, 643, 403, 408, 0,
  253, 0, 244, 417, 416, 0, 411, 0, 433, 270, 242, 0, 0, 419, 415, 617, 0, 609, 427, 408, 0, 243,
  0, 250, 442, 415, 0, 0, 425, 412, 436, 0, 413, 609, 616, 0, 418, 0, 408, 439, 426, 0, 0, 606,
  605, 608, 0, 636, 445, 427, 0, 0, 401, 406, 616, 0, 619, 808, 785, 0, 0, 648, 628, 612, 611, 0,
  0, 444, 410, 446, 406, 0, 425, 0, 408, 625, 601, 0, 614, 608, 0, 0, 787, 778, 410, 0, 420, 603,
  667, 0, 255, 261, 0, 0, 423, 425, 626, 0, 610, 422, 426, 0, 436, 0, 421, 240, 0, 249, 413, 414,
  0, 0, 403, 425, 423, 0, 417, 604, 614, 0, 260, 243, 0, 0, 433, 414]

theorem paths_eq : openPaths subDepth (top 80) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 80) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 8 13 16 18 20 22 27 29 30 31 34 36 38 42 46 47 50 53 57 61 62 65 68
  71 73 77 78 80 81 85 86 89 93 95 96 97 100 102 104 106 110 112 115 116 117
  119 120 121 124 125 126 128 129 130 133 135 137 139 143 146 149 153 155 157
  162 165 166 169 170 171 173 175 180 183 187 192 194 196 201 205 207 210 211
  215 217 221 222 224 226 230 233 234 235 238 239 240 241 245 247 251 253 255
  256 259 260 261 264 265 268 273 275 277 281 285 289 291 294 295 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 80) :=
  covered_of_runs_from hV (top_valid 80) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part080
