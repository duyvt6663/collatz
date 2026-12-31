import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 10 of 93 (222 runs). -/

namespace Collatz.Floor41.Part010

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 16, 272, 144, 400, 80, 336, 464, 48, 304, 176, 432, 112, 368, 240,
  496, 264, 136, 392, 168, 424, 104, 232, 488, 258, 130, 386, 66, 322, 194, 450, 34, 290, 162, 418,
  98, 354, 226, 482, 50, 306, 178, 434, 114, 370, 26, 282, 410, 218, 474, 58, 186, 442, 6, 262,
  134, 390, 70, 326, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 214, 470,
  54, 310, 182, 438, 118, 374, 246, 502, 14, 270, 142, 398, 78, 334, 462, 46, 302, 174, 430, 110,
  366, 238, 494, 30, 286, 158, 62, 318, 126, 382, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 480, 427, 261, 0, 293, 436, 461, 0, 0, 647, 683, 259, 0, 269, 459, 457, 0, 266, 0, 262, 435,
  446, 0, 0, 660, 635, 435, 0, 444, 422, 441, 0, 0, 273, 257, 248, 277, 0, 0, 634, 644, 440, 0,
  441, 848, 858, 0, 0, 651, 669, 439, 0, 457, 255, 247, 0, 0, 449, 443, 647, 0, 665, 0, 252, 259,
  268, 0, 262, 449, 465, 0, 0, 256, 255, 461, 0, 450, 445, 464, 0, 435, 0, 452, 651, 676, 0, 0,
  267, 256, 263, 0, 267, 462, 441, 0, 0, 437, 444, 255, 0, 249, 444, 442, 0, 0, 667, 637, 446, 0,
  455, 628, 647, 0, 0, 257, 255, 452, 0, 438, 434, 438, 0, 0, 686, 657, 655, 0, 667, 846, 858, 0,
  253, 257, 0, 0, 453, 438, 652, 0, 641, 444, 448, 0, 0, 450, 456, 254, 0, 259, 423, 441, 0, 0,
  648, 637, 435, 430, 0, 436, 431, 0, 0, 274, 254, 260, 0, 264, 0, 428, 431, 259, 0, 269, 0, 856,
  845, 681, 0, 648, 433, 430, 0, 0, 694, 636, 1033, 0, 1029, 849, 845, 0, 0, 836, 907, 655, 0, 643,
  705, 644, 0, 0, 449, 437, 424, 0, 426, 252, 261, 0, 0, 639, 634, 447, 0, 436, 841, 846, 0, 0,
  665, 659, 471, 0, 431, 666, 632, 0, 0, 258, 261, 433, 0, 437, 470, 0, 432, 264, 248, 0, 0, 662,
  670, 856, 0, 841, 650, 645, 0, 0, 444, 441, 651, 0, 694, 436, 428, 0, 0, 466, 437, 250, 0, 269,
  265, 259, 0, 0, 440, 426, 650, 0, 656, 436, 460, 0, 0, 437, 424, 247, 0, 256, 0, 263, 270, 646,
  0, 665, 440, 431, 0, 0, 847, 835, 657, 0, 643, 433, 439, 0, 0, 289, 263, 440, 0, 482, 663, 666,
  0, 0, 252, 251, 429, 0, 436, 267, 271, 0, 264, 262, 0, 0, 443, 438, 0, 447, 456, 654, 0, 637, 0,
  476, 449]

theorem paths_eq : openPaths subDepth (top 10) = paths := by decide +kernel

theorem paths_len : paths.length = 111 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 10) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 11 14 16 21 25 26 29 31 36 41 44 45 46 49 50 53 58 60 62 65 69 73 77
  79 83 85 89 93 97 101 106 107 110 112 117 120 124 125 126 128 129 130 133
  138 140 142 146 150 154 155 157 160 165 170 175 176 177 179 181 185 186 188
  189 190 193 194 195 197 198 199 203 206 211 212 215 216 217 220 221 224 226
  231 234 237 241 242 243 245 246 247 251 254 256 260 264 269 272 274 278 283
  285 287 289 292 293 294 296 298 303 306 307 311 315 322 325 327 329 332 333

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 10) :=
  covered_of_runs_from hV (top_valid 10) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part010
