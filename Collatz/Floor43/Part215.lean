import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 215 of 290 (202 runs). -/

namespace Collatz.Floor43.Part215

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  144, 400, 80, 336, 208, 48, 304, 264, 136, 392, 168, 424, 104, 360, 232, 488, 24, 280, 344, 216,
  472, 1, 257, 129, 385, 65, 321, 33, 289, 161, 177, 433, 113, 369, 241, 201, 457, 41, 297, 105,
  233, 489, 3, 259, 131, 387, 67, 323, 195, 451, 35, 163, 419, 227, 483, 19, 275, 147, 403, 83,
  339, 467, 51, 307, 179, 435, 115, 371, 243, 499, 11, 267, 331, 203, 459, 43, 299, 171, 427, 107,
  363, 235, 491, 263, 135, 391, 199, 455, 39, 295, 167, 423, 103, 359, 231, 487, 23, 279, 343, 215,
  471]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  432, 0, 422, 245, 235, 0, 0, 415, 425, 620, 0, 614, 409, 462, 0, 254, 0, 267, 416, 440, 0, 437,
  0, 422, 426, 424, 0, 0, 601, 629, 606, 0, 593, 417, 419, 0, 0, 424, 395, 614, 0, 614, 794, 838,
  0, 0, 611, 607, 246, 0, 248, 419, 430, 0, 0, 403, 422, 436, 0, 404, 627, 631, 0, 420, 415, 0, 0,
  607, 636, 778, 0, 794, 615, 639, 0, 0, 613, 646, 430, 0, 416, 439, 0, 416, 626, 616, 0, 0, 441,
  454, 409, 0, 426, 254, 256, 0, 0, 412, 411, 607, 0, 624, 413, 442, 0, 425, 0, 419, 260, 250, 0,
  0, 405, 413, 243, 0, 252, 431, 0, 407, 0, 604, 604, 414, 0, 402, 783, 0, 795, 636, 622, 0, 0,
  644, 619, 436, 0, 411, 231, 250, 0, 0, 403, 407, 413, 0, 414, 656, 613, 0, 0, 420, 424, 611, 626,
  0, 0, 409, 417, 0, 236, 249, 443, 0, 423, 411, 463, 0, 0, 606, 624, 771, 0, 788, 651, 630, 0, 0,
  636, 608, 427, 0, 400, 0, 415, 407, 617, 0, 623, 784, 774, 0, 0, 787, 786, 982, 0, 995, 424, 435,
  0, 0, 638, 613, 783, 0, 786, 622, 619, 0, 0, 260, 256, 426, 0, 417, 422, 423, 0, 0, 412, 433,
  619, 0, 601, 636, 617, 0, 0, 789, 802, 406, 0, 420, 627, 622, 0, 0, 424, 426, 237, 0, 252, 606,
  616, 0, 0, 417, 426, 0, 421, 421, 403, 0, 413, 612, 637, 0, 420, 414, 0, 0, 288, 249, 412, 0,
  427, 256, 247, 0, 0, 617, 642, 431, 0, 424, 413, 415, 0, 0, 616, 611, 801, 0, 839, 611, 607, 0,
  0, 244, 248, 436, 0, 440, 458, 408, 0, 0, 441, 428, 614, 0, 603]

theorem paths_eq : openPaths subDepth (top 215) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 215) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 18 21 24 28 29 30 32 34 38 41 42 43 46 47 51 55 57 60 61 64 68
  69 71 72 73 76 77 80 83 85 89 92 97 99 101 103 107 112 116 121 122 125 126
  128 129 130 133 134 137 142 144 147 148 152 154 158 162 165 169 170 171 173
  174 175 178 179 182 185 188 189 190 193 194 195 197 198 202 203 204 206 207
  208 213 216 220 222 224 225 226 229 230 231 234 235 239 243 244 248 251 254
  256 259 264 268 272 275 277 281 282 284 285 286 291 294 298 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 215) :=
  covered_of_runs_from hV (top_valid 215) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part215
