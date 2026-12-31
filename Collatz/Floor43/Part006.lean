import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 6 of 290 (202 runs). -/

namespace Collatz.Floor43.Part006

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 416, 96, 352, 16, 272, 336, 208, 464, 48, 304, 176, 432, 112, 368, 240, 496, 20, 276,
  404, 84, 340, 52, 308, 180, 436, 116, 372, 244, 500, 12, 268, 140, 396, 76, 332, 204, 460, 44,
  300, 108, 236, 492, 28, 156, 412, 92, 348, 220, 476, 60, 316, 188, 444, 124, 380, 252, 508, 18,
  274, 50, 306, 178, 114, 370, 138, 394, 74, 330, 202, 458, 106, 362, 234, 314, 186, 442, 250, 506,
  33, 289, 417, 97, 353, 337, 209, 465, 49, 305, 177, 433, 241, 497, 281, 153, 409, 217, 473, 121,
  377]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 611, 618, 423, 0, 410, 0, 435, 419, 251, 0, 244, 438, 415, 0, 236, 256, 0, 0, 420, 455, 431,
  0, 413, 410, 426, 0, 0, 611, 616, 615, 0, 604, 838, 789, 0, 0, 406, 408, 619, 0, 608, 458, 437,
  0, 0, 249, 246, 606, 0, 625, 406, 419, 0, 0, 608, 604, 425, 0, 417, 0, 418, 446, 253, 0, 238,
  473, 450, 0, 420, 424, 0, 0, 611, 626, 414, 0, 442, 236, 246, 0, 0, 611, 617, 807, 0, 796, 413,
  402, 0, 0, 630, 625, 637, 0, 636, 423, 406, 0, 0, 263, 238, 410, 0, 433, 809, 783, 0, 0, 609,
  595, 607, 0, 643, 424, 410, 0, 0, 430, 410, 255, 0, 239, 423, 0, 446, 0, 638, 639, 418, 0, 425,
  412, 409, 0, 632, 0, 616, 423, 422, 0, 0, 413, 437, 617, 0, 616, 779, 800, 0, 0, 608, 622, 594,
  0, 599, 793, 793, 0, 0, 444, 473, 640, 0, 618, 627, 635, 0, 0, 795, 794, 795, 0, 791, 958, 975,
  0, 248, 0, 244, 423, 424, 0, 0, 419, 410, 633, 0, 624, 438, 412, 0, 413, 0, 412, 278, 270, 0,
  611, 0, 626, 418, 434, 0, 0, 407, 413, 622, 0, 620, 775, 786, 0, 0, 609, 602, 415, 427, 0, 0,
  614, 611, 409, 0, 414, 0, 430, 421, 408, 0, 431, 611, 617, 0, 419, 445, 0, 0, 257, 259, 623, 0,
  620, 422, 408, 0, 416, 0, 409, 242, 238, 0, 0, 438, 438, 415, 424, 0, 0, 415, 422, 611, 0, 599,
  596, 616, 0, 0, 782, 807, 424, 0, 411, 630, 615, 0, 634, 621, 0, 0, 411, 411, 0, 425, 427, 426,
  0, 430, 634, 617, 0, 409, 414, 0, 0, 249, 256, 239, 257, 0, 0, 430, 436]

theorem paths_eq : openPaths subDepth (top 6) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 6) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 8 12 16 21 24 28 29 30 32 33 34 37 39 41 43 48 50 52 56 59 62 66 69
  73 74 77 82 83 84 86 87 91 92 93 95 97 102 105 106 109 110 111 113 115 119
  123 127 128 131 133 137 139 143 146 147 148 151 152 153 155 156 157 160 162
  164 165 166 169 170 171 173 174 175 177 181 185 188 190 194 198 200 202 206
  209 210 211 214 215 217 221 224 227 230 232 235 240 242 244 248 253 255 259
  261 263 264 265 268 269 270 273 274 276 277 281 284 287 289 292 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 6) :=
  covered_of_runs_from hV (top_valid 6) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part006
