import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 27 of 290 (202 runs). -/

namespace Collatz.Floor43.Part027

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 416, 96, 352, 224, 480, 16, 272, 144, 400, 80, 336,
  208, 464, 176, 432, 112, 368, 496, 280, 152, 408, 216, 472, 56, 312, 184, 440, 120, 376, 248,
  504, 292, 164, 420, 228, 484, 148, 404, 84, 340, 212, 52, 308, 180, 436, 116, 372, 244, 500, 150,
  406, 54, 182, 438, 246, 502, 14, 270, 78, 334, 206, 462, 110, 238, 494, 62, 318, 190, 126, 382,
  293, 165, 421, 229, 485, 85, 341, 213, 53, 309, 181, 437, 117, 373, 29, 285, 157, 93, 349, 253,
  509]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  612, 627, 0, 0, 795, 797, 778, 0, 780, 1001, 997, 0, 0, 430, 412, 611, 0, 647, 794, 790, 0, 0,
  642, 627, 617, 0, 633, 406, 452, 0, 434, 0, 427, 830, 771, 0, 0, 611, 622, 625, 0, 611, 420, 412,
  0, 0, 250, 238, 426, 0, 420, 421, 415, 0, 0, 599, 615, 641, 0, 604, 421, 408, 0, 0, 605, 636,
  808, 0, 812, 238, 0, 249, 416, 419, 0, 0, 623, 617, 415, 0, 423, 0, 415, 408, 0, 439, 447, 419,
  0, 414, 606, 604, 0, 411, 409, 0, 0, 240, 241, 437, 0, 421, 251, 241, 0, 0, 621, 624, 406, 0,
  421, 417, 425, 0, 0, 600, 609, 813, 0, 779, 597, 611, 0, 0, 407, 417, 421, 0, 425, 604, 608, 0,
  430, 414, 0, 0, 245, 241, 0, 419, 427, 242, 0, 235, 426, 420, 0, 0, 604, 622, 429, 0, 419, 0,
  424, 418, 607, 0, 620, 783, 784, 0, 0, 641, 591, 632, 0, 633, 416, 410, 0, 0, 265, 254, 415, 0,
  416, 430, 420, 0, 0, 248, 244, 424, 410, 0, 640, 0, 618, 412, 407, 0, 247, 248, 0, 0, 418, 418,
  597, 0, 592, 417, 420, 0, 802, 793, 0, 0, 596, 622, 608, 0, 617, 421, 441, 0, 403, 0, 452, 0,
  608, 610, 409, 0, 425, 418, 0, 400, 600, 617, 0, 0, 428, 419, 430, 398, 0, 0, 266, 256, 429, 0,
  431, 465, 415, 0, 0, 619, 605, 0, 436, 441, 246, 0, 253, 0, 417, 405, 648, 0, 603, 426, 441, 0,
  402, 0, 434, 623, 597, 0, 0, 799, 777, 619, 0, 604, 607, 619, 0, 0, 444, 418, 410, 0, 423, 601,
  598, 0, 0, 430, 432, 438, 419, 0, 0, 235, 242, 0, 435, 429, 240, 0, 244]

theorem paths_eq : openPaths subDepth (top 27) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 27) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 8 9 10 13 15 17 18 19 22 23 24 26 28 32 33 34 37 38 39 41 43 48
  51 55 56 57 59 61 65 66 68 71 76 77 80 83 86 89 91 94 99 103 107 110 112
  116 117 119 120 121 125 128 130 133 139 143 148 149 152 155 158 159 160 163
  164 165 167 169 174 177 182 186 188 190 196 198 200 202 204 205 208 209 210
  212 214 218 221 224 227 229 233 235 240 243 247 248 251 256 258 260 262 266
  268 271 272 273 275 276 277 281 284 286 290 292 298 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 27) :=
  covered_of_runs_from hV (top_valid 27) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part027
