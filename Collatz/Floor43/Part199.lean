import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 199 of 290 (202 runs). -/

namespace Collatz.Floor43.Part199

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  36, 292, 164, 100, 356, 84, 212, 468, 52, 308, 180, 436, 244, 500, 28, 156, 412, 220, 476, 124,
  380, 21, 277, 53, 309, 437, 117, 373, 141, 397, 77, 333, 205, 461, 109, 365, 493, 61, 189, 445,
  253, 509, 35, 291, 163, 99, 355, 19, 275, 83, 211, 467, 51, 307, 179, 435, 115, 371, 243, 499,
  23, 279, 151, 87, 343, 55, 311, 183, 439, 119, 375, 247, 503, 15, 271, 143, 399, 79, 335, 207,
  463, 47, 303, 367, 239, 495, 287, 159, 415, 95, 351, 223, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  416, 0, 408, 617, 596, 0, 0, 415, 431, 411, 412, 0, 0, 240, 247, 433, 0, 429, 0, 607, 632, 411,
  0, 413, 805, 785, 0, 0, 616, 600, 612, 0, 624, 428, 428, 0, 418, 448, 0, 0, 609, 606, 426, 429,
  0, 639, 0, 603, 429, 413, 0, 256, 246, 0, 0, 399, 420, 416, 434, 0, 0, 246, 240, 452, 0, 407,
  238, 237, 0, 0, 626, 640, 449, 0, 425, 0, 406, 414, 252, 0, 243, 437, 433, 0, 426, 0, 431, 622,
  617, 0, 0, 610, 617, 439, 0, 411, 624, 610, 0, 0, 825, 790, 614, 617, 0, 0, 413, 441, 417, 408,
  0, 425, 412, 0, 614, 0, 592, 423, 422, 0, 260, 241, 0, 0, 412, 407, 0, 415, 422, 620, 0, 621,
  409, 413, 0, 415, 0, 417, 237, 236, 0, 418, 414, 0, 0, 242, 271, 0, 432, 412, 602, 622, 0, 0,
  439, 423, 780, 0, 768, 611, 594, 0, 0, 609, 610, 450, 0, 427, 248, 250, 0, 0, 425, 422, 418, 0,
  420, 606, 613, 0, 0, 416, 413, 613, 0, 644, 421, 428, 0, 424, 0, 427, 251, 245, 0, 619, 617, 0,
  0, 413, 413, 236, 0, 239, 418, 422, 0, 0, 798, 811, 624, 0, 614, 608, 654, 0, 0, 417, 421, 427,
  0, 423, 618, 621, 0, 0, 422, 423, 261, 0, 259, 653, 621, 0, 0, 762, 794, 434, 0, 411, 618, 610,
  0, 0, 274, 262, 419, 0, 417, 419, 414, 0, 0, 430, 426, 603, 0, 604, 0, 403, 418, 415, 0, 422,
  613, 636, 0, 0, 606, 602, 410, 0, 431, 641, 644, 0, 0, 786, 785, 819, 0, 780, 606, 615, 0, 0,
  598, 626, 421, 0, 421, 787, 805, 0, 0, 640, 630, 981, 0, 996, 795, 831, 0]

theorem paths_eq : openPaths subDepth (top 199) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 199) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 10 15 19 20 23 24 25 28 29 30 32 34 37 41 43 47 49 55 57 62 66 71
  74 77 81 84 87 88 91 92 95 97 100 101 102 103 107 109 112 116 118 124 127
  129 131 133 137 141 146 150 151 155 156 158 159 160 163 164 167 172 174 177
  178 182 185 187 191 195 196 200 204 208 209 210 212 213 214 218 221 223 227
  231 232 235 236 237 240 241 246 249 253 255 257 260 263 265 268 269 272 274
  277 278 279 281 282 283 286 287 290 291 292 295 296 297 299 300 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 199) :=
  covered_of_runs_from hV (top_valid 199) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part199
