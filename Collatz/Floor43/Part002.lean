import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 2 of 290 (202 runs). -/

namespace Collatz.Floor43.Part002

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 288, 160, 416, 224, 480, 16, 272, 144, 400, 80, 336, 208,
  48, 304, 176, 432, 112, 368, 240, 496, 8, 264, 72, 200, 456, 40, 296, 168, 424, 104, 360, 232,
  488, 4, 132, 388, 196, 452, 36, 292, 164, 420, 100, 356, 228, 484, 20, 276, 84, 212, 468, 198,
  454, 38, 294, 358, 230, 486, 174, 430, 110, 366, 494, 30, 286, 414, 62, 318, 126, 382, 254, 510,
  5, 133, 389, 165, 421, 101, 357, 229, 485, 21, 277, 85, 213, 469, 141, 397, 77, 333, 461, 45, 301]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  642, 607, 0, 0, 795, 772, 408, 0, 413, 605, 615, 0, 0, 423, 418, 246, 0, 244, 619, 597, 0, 0,
  429, 416, 438, 459, 0, 0, 441, 413, 628, 0, 642, 422, 0, 412, 253, 246, 0, 0, 601, 599, 430, 0,
  417, 607, 617, 0, 0, 775, 775, 439, 0, 409, 612, 621, 0, 0, 422, 406, 797, 770, 0, 0, 639, 602,
  957, 0, 959, 778, 781, 0, 0, 628, 625, 424, 0, 422, 611, 622, 0, 0, 823, 805, 417, 0, 427, 279,
  257, 0, 409, 417, 0, 643, 0, 593, 451, 410, 0, 0, 793, 771, 629, 0, 622, 637, 657, 0, 0, 445,
  421, 254, 0, 251, 433, 430, 0, 0, 419, 415, 635, 0, 623, 0, 422, 407, 628, 613, 0, 0, 413, 430,
  0, 248, 252, 419, 0, 421, 243, 249, 0, 0, 426, 415, 409, 0, 448, 611, 663, 0, 0, 613, 609, 423,
  0, 427, 645, 603, 0, 0, 781, 817, 417, 0, 407, 248, 243, 0, 419, 433, 0, 627, 0, 624, 415, 416,
  0, 252, 253, 0, 0, 424, 408, 251, 0, 253, 405, 408, 0, 0, 422, 413, 424, 0, 424, 608, 626, 0,
  236, 244, 0, 0, 420, 415, 602, 0, 613, 412, 460, 0, 416, 0, 442, 663, 616, 0, 0, 422, 421, 452,
  422, 0, 433, 0, 422, 630, 658, 0, 623, 609, 0, 0, 789, 773, 422, 0, 452, 632, 613, 0, 421, 0,
  432, 0, 617, 617, 412, 0, 417, 415, 429, 0, 0, 612, 624, 669, 0, 599, 416, 432, 0, 0, 606, 641,
  769, 0, 824, 410, 418, 0, 0, 244, 272, 0, 406, 458, 612, 627, 0, 0, 434, 426, 241, 247, 0, 0,
  411, 416, 619, 0, 631, 422, 414, 0, 419, 0, 421, 421, 414, 0, 0, 249, 246]

theorem paths_eq : openPaths subDepth (top 2) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 2) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 9 10 14 18 19 23 25 29 32 35 40 41 44 46 49 50 51 54 55 59 60
  61 64 65 66 68 69 70 73 74 77 79 82 83 84 88 93 95 97 100 101 102 104 105
  106 110 114 118 120 122 125 127 131 135 139 144 147 148 151 152 155 157 160
  161 162 166 171 173 175 181 185 190 192 195 196 202 204 206 208 212 214 218
  220 224 226 228 229 232 233 234 237 238 242 245 248 250 254 255 257 259 263
  264 266 267 272 276 277 281 286 288 290 292 296 298 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 2) :=
  covered_of_runs_from hV (top_valid 2) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part002
