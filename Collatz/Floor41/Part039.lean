import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 39 of 93 (222 runs). -/

namespace Collatz.Floor41.Part039

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 80, 336, 208, 368, 240, 496, 168, 424, 104, 360, 232, 488, 24, 280, 152, 408, 88, 344,
  216, 472, 56, 184, 440, 120, 376, 248, 504, 260, 132, 388, 68, 324, 196, 452, 36, 292, 164, 420,
  100, 356, 228, 484, 84, 340, 468, 308, 180, 436, 116, 372, 12, 268, 76, 332, 204, 460, 44, 300,
  172, 428, 108, 364, 236, 492, 28, 284, 156, 412, 92, 348, 220, 476, 60, 316, 188, 444, 124, 380,
  252, 508, 262, 134, 390, 70, 326, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 54, 310, 182,
  438, 118, 374, 30, 286, 414, 222, 478, 62, 190, 446]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  425, 432, 0, 0, 262, 262, 0, 678, 652, 459, 0, 468, 452, 433, 0, 0, 254, 259, 253, 0, 258, 455,
  437, 0, 263, 0, 245, 434, 432, 0, 0, 431, 453, 283, 0, 305, 440, 473, 0, 0, 644, 640, 656, 0,
  654, 838, 852, 0, 0, 655, 661, 450, 0, 447, 648, 690, 0, 0, 437, 456, 440, 0, 443, 271, 258, 0,
  0, 260, 266, 453, 439, 0, 0, 263, 284, 269, 0, 266, 453, 429, 0, 0, 643, 666, 452, 0, 441, 0,
  259, 271, 256, 0, 261, 441, 441, 0, 0, 461, 461, 243, 0, 252, 450, 438, 0, 0, 637, 698, 441, 0,
  436, 671, 672, 0, 0, 263, 270, 449, 0, 437, 468, 439, 0, 0, 634, 650, 656, 0, 628, 887, 838, 0,
  458, 0, 449, 261, 261, 0, 286, 0, 252, 0, 446, 448, 666, 0, 656, 453, 445, 0, 0, 438, 445, 259,
  0, 261, 427, 0, 437, 273, 259, 0, 653, 650, 0, 0, 455, 473, 439, 0, 436, 251, 252, 0, 0, 452,
  435, 259, 0, 248, 435, 439, 0, 0, 643, 642, 856, 0, 843, 652, 671, 0, 0, 449, 432, 640, 0, 644,
  840, 853, 0, 0, 655, 640, 452, 0, 468, 629, 651, 0, 0, 440, 445, 661, 0, 631, 245, 248, 0, 0,
  433, 464, 641, 0, 642, 850, 836, 0, 0, 657, 649, 449, 0, 433, 834, 873, 0, 0, 1040, 1046, 652, 0,
  671, 865, 886, 0, 274, 243, 0, 0, 260, 249, 433, 0, 464, 467, 440, 0, 0, 250, 247, 460, 0, 476,
  681, 631, 0, 0, 442, 456, 660, 0, 638, 274, 244, 0, 0, 438, 433, 458, 0, 444, 650, 639, 0, 0,
  643, 665, 843, 0, 868, 266, 0, 286, 444, 436, 0, 0, 645, 629, 456, 0, 477, 433, 449, 0, 0, 264,
  259, 460, 0, 460, 654, 650, 0, 432, 0, 443, 447, 0, 427, 259, 260, 0, 0, 255, 271, 429, 449, 0,
  0, 265, 258]

theorem paths_eq : openPaths subDepth (top 39) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 39) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 11 13 18 22 27 31 33 37 41 42 44 45 46 49 50 53 55 59 62 67 70 75 79
  83 86 90 94 98 102 106 107 110 112 116 120 124 125 126 128 129 130 132 135
  142 144 146 148 152 156 160 163 167 170 175 179 184 185 186 188 189 190 194
  197 198 199 202 203 206 208 212 215 220 222 224 225 226 229 230 233 234 235
  238 239 240 242 243 244 247 252 255 260 263 265 269 272 277 279 282 283 286
  287 288 290 293 295 299 302 304 309 312 313 317 320 325 328 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 39) :=
  covered_of_runs_from hV (top_valid 39) paths_eq (by decide) (by decide)
    (fun i hi => a118 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part039
