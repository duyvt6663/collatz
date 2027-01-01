import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 208 of 290 (202 runs). -/

namespace Collatz.Floor43.Part208

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  18, 274, 402, 82, 338, 242, 498, 74, 330, 458, 42, 298, 170, 426, 106, 362, 26, 154, 410, 218,
  474, 137, 393, 73, 329, 457, 41, 297, 169, 425, 105, 361, 233, 489, 25, 153, 409, 217, 473, 5,
  261, 133, 389, 69, 325, 197, 453, 165, 421, 101, 357, 229, 21, 277, 149, 85, 341, 213, 469, 53,
  309, 181, 437, 117, 373, 245, 501, 13, 141, 397, 205, 461, 45, 301, 173, 429, 109, 365, 237, 493,
  3, 259, 67, 323, 195, 451, 355, 227, 483, 51, 307, 435, 115, 371, 139, 395, 299, 171, 427, 235,
  491]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  609, 619, 0, 0, 440, 399, 421, 425, 0, 0, 247, 243, 414, 0, 426, 243, 0, 240, 428, 435, 0, 621,
  0, 626, 433, 424, 0, 415, 0, 420, 640, 629, 0, 0, 426, 413, 630, 0, 612, 797, 791, 0, 0, 406,
  429, 615, 0, 618, 418, 0, 411, 0, 603, 629, 424, 0, 428, 250, 0, 261, 418, 433, 0, 242, 0, 242,
  425, 431, 0, 0, 606, 604, 403, 0, 427, 0, 412, 424, 602, 0, 603, 414, 416, 0, 0, 617, 631, 800,
  0, 797, 417, 427, 0, 0, 624, 623, 437, 0, 427, 260, 256, 0, 0, 400, 419, 622, 631, 0, 0, 416,
  418, 0, 244, 245, 422, 0, 415, 431, 0, 418, 246, 242, 0, 0, 643, 608, 408, 0, 408, 432, 427, 0,
  0, 607, 656, 797, 0, 786, 628, 635, 0, 419, 422, 0, 0, 248, 246, 426, 0, 461, 617, 612, 0, 0,
  409, 414, 409, 411, 0, 0, 619, 623, 417, 0, 416, 0, 625, 622, 793, 0, 774, 487, 399, 0, 0, 635,
  608, 617, 0, 625, 408, 414, 0, 0, 614, 636, 797, 0, 815, 974, 976, 0, 0, 781, 809, 620, 0, 605,
  795, 794, 0, 0, 432, 426, 613, 636, 0, 0, 419, 424, 0, 252, 260, 426, 0, 431, 253, 249, 0, 0,
  405, 414, 410, 0, 426, 617, 636, 0, 0, 606, 619, 416, 0, 424, 634, 626, 0, 0, 798, 778, 407, 422,
  0, 0, 622, 601, 0, 624, 623, 803, 0, 784, 424, 459, 0, 0, 642, 614, 0, 434, 408, 433, 0, 408,
  603, 620, 0, 617, 617, 0, 0, 406, 420, 430, 409, 0, 0, 239, 252, 431, 0, 406, 0, 237, 233, 419,
  0, 413, 410, 0, 422, 425, 430, 0, 0, 633, 626, 0, 395, 424, 252, 0, 251]

theorem paths_eq : openPaths subDepth (top 208) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 208) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 7 12 17 21 23 25 29 31 35 38 39 40 43 45 47 50 53 56 60 65 70 71 74
  77 80 82 86 87 89 90 94 95 98 103 105 106 110 114 117 121 125 128 130 134
  135 137 138 139 142 147 150 151 155 157 161 164 167 168 170 171 175 176 177
  179 181 185 186 188 189 190 193 194 195 197 198 199 202 204 205 209 213 217
  222 225 226 229 230 233 235 238 239 240 244 245 247 248 249 251 252 256 257
  260 263 265 267 268 272 274 279 284 288 291 295 296 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 208) :=
  covered_of_runs_from hV (top_valid 208) paths_eq (by decide) (by decide)
    (fun i hi => a118 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part208
