import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 87 of 290 (202 runs). -/

namespace Collatz.Floor43.Part087

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  36, 164, 420, 228, 484, 84, 340, 468, 52, 308, 180, 436, 116, 372, 28, 284, 412, 92, 348, 252,
  508, 149, 405, 309, 181, 437, 245, 501, 13, 269, 77, 333, 205, 461, 365, 237, 493, 61, 317, 445,
  125, 381, 35, 163, 419, 227, 483, 147, 403, 83, 339, 467, 51, 307, 179, 435, 115, 371, 243, 499,
  23, 151, 407, 215, 471, 55, 311, 183, 439, 119, 375, 247, 503, 15, 271, 143, 399, 79, 335, 207,
  463, 175, 431, 111, 367, 239, 31, 287, 159, 95, 351, 223, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 430, 444, 629, 638, 0, 0, 413, 411, 0, 246, 243, 429, 0, 415, 0, 613, 596, 410, 0, 406, 0,
  429, 424, 659, 0, 624, 417, 422, 0, 0, 620, 647, 768, 0, 786, 414, 429, 0, 0, 621, 633, 616, 0,
  620, 456, 464, 0, 429, 0, 422, 263, 244, 0, 0, 410, 404, 0, 253, 258, 429, 0, 426, 245, 269, 0,
  0, 415, 410, 0, 427, 419, 413, 0, 453, 627, 627, 0, 434, 422, 0, 0, 250, 244, 411, 0, 418, 607,
  606, 0, 636, 598, 0, 0, 811, 790, 413, 0, 409, 616, 601, 0, 424, 431, 0, 0, 436, 424, 617, 0,
  620, 618, 0, 625, 406, 422, 0, 472, 0, 405, 237, 253, 0, 0, 414, 459, 407, 399, 0, 642, 0, 647,
  419, 429, 0, 257, 255, 0, 0, 422, 409, 0, 240, 245, 448, 0, 412, 640, 598, 0, 0, 418, 414, 410,
  473, 0, 0, 624, 617, 442, 0, 471, 604, 623, 0, 0, 821, 800, 411, 0, 420, 640, 593, 0, 0, 423,
  416, 237, 0, 248, 401, 434, 0, 614, 0, 630, 421, 416, 0, 246, 246, 0, 0, 429, 416, 246, 0, 236,
  411, 421, 0, 0, 410, 414, 603, 0, 609, 640, 600, 0, 0, 418, 421, 632, 0, 661, 778, 801, 0, 0,
  428, 413, 236, 0, 271, 629, 666, 0, 0, 404, 420, 442, 0, 424, 608, 644, 0, 0, 796, 812, 632, 0,
  607, 419, 0, 409, 264, 237, 0, 0, 413, 435, 643, 0, 605, 425, 431, 0, 420, 0, 426, 599, 645, 0,
  0, 433, 432, 636, 603, 0, 0, 795, 766, 410, 0, 424, 630, 607, 0, 0, 634, 645, 420, 0, 429, 610,
  641, 0, 0, 817, 808, 949, 0, 953, 791, 802, 0, 0, 656, 604, 773, 0, 791]

theorem paths_eq : openPaths subDepth (top 87) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 87) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 12 16 17 20 23 26 28 32 33 35 36 40 41 42 44 46 50 55 59 63 68 71
  74 76 79 84 87 88 90 91 94 95 96 99 100 103 107 110 111 113 115 119 124 126
  129 131 133 139 143 147 148 152 154 158 161 163 166 167 168 171 172 176 180
  183 185 187 193 197 202 204 206 207 208 212 215 216 217 220 224 226 230 233
  235 238 239 240 242 245 250 252 254 256 260 262 266 268 271 272 273 276 277
  280 281 284 286 289 290 291 293 294 295 298 299 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 87) :=
  covered_of_runs_from hV (top_valid 87) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part087
