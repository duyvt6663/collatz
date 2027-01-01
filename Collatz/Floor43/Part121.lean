import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 121 of 290 (202 runs). -/

namespace Collatz.Floor43.Part121

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  132, 388, 68, 324, 196, 36, 292, 12, 268, 332, 204, 460, 156, 412, 92, 348, 220, 476, 124, 380,
  252, 165, 421, 101, 357, 229, 21, 277, 149, 53, 309, 117, 373, 245, 501, 29, 285, 93, 221, 477,
  189, 445, 11, 267, 331, 203, 459, 27, 283, 155, 411, 91, 347, 219, 475, 187, 443, 123, 379, 251,
  7, 263, 135, 391, 71, 327, 455, 39, 295, 167, 423, 103, 359, 231, 487, 23, 151, 407, 215, 471,
  55, 311, 183, 439, 119, 375, 247, 503, 31, 287, 159, 415, 95, 351, 223, 479, 319, 191, 447, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 409, 416, 247, 0, 243, 425, 423, 0, 0, 606, 624, 410, 0, 454, 0, 254, 248, 410, 0, 439, 0,
  246, 243, 440, 0, 422, 442, 424, 0, 0, 423, 412, 626, 0, 610, 0, 603, 606, 446, 0, 438, 459, 406,
  0, 0, 609, 621, 798, 0, 792, 642, 647, 0, 405, 0, 410, 636, 634, 0, 0, 419, 426, 0, 424, 445,
  260, 0, 266, 421, 457, 0, 0, 647, 605, 422, 0, 421, 0, 416, 428, 608, 0, 649, 409, 419, 0, 623,
  645, 0, 0, 422, 413, 0, 808, 785, 635, 0, 609, 624, 612, 0, 0, 431, 417, 408, 420, 0, 0, 250,
  250, 0, 420, 406, 638, 599, 0, 0, 435, 428, 0, 420, 440, 253, 0, 247, 250, 244, 0, 0, 418, 422,
  411, 0, 410, 431, 415, 0, 0, 635, 603, 0, 439, 419, 250, 0, 253, 618, 671, 0, 0, 426, 412, 423,
  0, 425, 631, 615, 0, 0, 815, 792, 607, 0, 608, 440, 0, 413, 247, 250, 0, 0, 418, 429, 610, 0,
  600, 438, 422, 0, 407, 0, 411, 606, 631, 0, 0, 800, 811, 604, 0, 630, 617, 600, 0, 0, 412, 424,
  409, 438, 0, 0, 604, 630, 814, 0, 839, 811, 799, 0, 0, 974, 966, 432, 0, 417, 602, 605, 0, 0,
  780, 792, 616, 0, 625, 412, 422, 0, 608, 0, 636, 418, 412, 0, 250, 274, 0, 0, 412, 421, 254, 0,
  250, 420, 422, 0, 0, 405, 448, 639, 0, 605, 607, 644, 0, 0, 443, 401, 597, 0, 614, 809, 804, 0,
  642, 0, 612, 788, 784, 0, 0, 415, 427, 654, 0, 604, 412, 400, 0, 0, 257, 252, 616, 0, 626, 422,
  407, 0, 437, 0, 414, 418, 416, 0, 0, 611, 637, 0, 409, 416, 250, 0, 242]

theorem paths_eq : openPaths subDepth (top 121) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 121) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 18 23 27 31 33 35 37 38 41 43 47 48 50 51 52 56 58 62 65 69
  73 74 77 80 83 85 88 92 94 95 96 98 99 100 104 106 112 114 115 119 122 126
  131 134 136 140 143 147 148 152 155 157 160 161 162 164 167 172 174 176 178
  182 184 187 188 189 191 192 193 197 199 203 204 206 207 208 211 212 213 216
  217 220 221 222 224 226 230 232 238 242 247 249 251 252 253 257 260 261 262
  264 266 267 268 271 273 275 277 282 284 286 290 292 296 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 121) :=
  covered_of_runs_from hV (top_valid 121) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part121
