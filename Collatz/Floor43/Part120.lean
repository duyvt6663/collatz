import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 120 of 290 (202 runs). -/

namespace Collatz.Floor43.Part120

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 128, 384, 192, 448, 16, 272, 144, 400, 80, 336, 48, 304, 432, 216, 472, 56, 312, 376, 248,
  504, 273, 145, 401, 209, 465, 113, 369, 329, 201, 457, 41, 297, 169, 425, 233, 489, 25, 281, 409,
  89, 345, 19, 275, 147, 403, 83, 339, 211, 467, 179, 435, 115, 371, 499, 139, 395, 75, 331, 203,
  43, 299, 171, 427, 107, 363, 235, 491, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 187, 443,
  123, 251, 507, 15, 271, 143, 399, 79, 335, 207, 463, 47, 303, 431, 111, 367, 191, 447, 127, 383,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  431, 0, 424, 0, 644, 650, 421, 0, 435, 262, 0, 249, 404, 412, 0, 605, 603, 0, 0, 423, 426, 610,
  0, 602, 812, 778, 0, 0, 415, 460, 604, 0, 612, 629, 0, 608, 417, 419, 0, 412, 0, 431, 234, 0,
  245, 410, 401, 0, 0, 253, 250, 414, 0, 414, 419, 414, 0, 0, 410, 418, 610, 0, 617, 418, 0, 425,
  434, 408, 0, 0, 608, 617, 0, 402, 413, 254, 0, 248, 0, 242, 248, 413, 0, 426, 0, 429, 421, 416,
  0, 445, 637, 615, 0, 0, 637, 648, 782, 0, 806, 416, 419, 0, 0, 614, 622, 0, 606, 600, 429, 0,
  418, 633, 613, 0, 0, 440, 416, 411, 419, 0, 0, 254, 255, 420, 0, 439, 242, 240, 0, 0, 415, 407,
  412, 0, 437, 644, 630, 0, 0, 651, 613, 413, 0, 438, 638, 635, 0, 0, 785, 808, 0, 240, 240, 422,
  0, 421, 617, 653, 0, 0, 416, 428, 414, 423, 0, 411, 435, 0, 0, 244, 237, 414, 0, 421, 635, 618,
  0, 0, 418, 413, 420, 433, 0, 0, 612, 616, 835, 0, 804, 632, 601, 0, 0, 606, 618, 420, 0, 420,
  241, 243, 0, 0, 416, 420, 614, 0, 645, 429, 408, 0, 0, 592, 616, 765, 0, 808, 960, 944, 0, 0,
  795, 803, 616, 0, 597, 815, 774, 0, 0, 630, 612, 797, 0, 787, 433, 415, 0, 0, 612, 613, 417, 0,
  429, 0, 609, 622, 416, 0, 410, 609, 0, 615, 442, 411, 0, 0, 622, 627, 777, 0, 786, 417, 423, 0,
  0, 605, 625, 419, 0, 429, 237, 241, 0, 0, 636, 626, 426, 0, 443, 0, 412, 429, 238, 0, 246, 415,
  419, 0, 0, 244, 262, 425, 0, 421, 631, 637, 0, 0, 414, 416, 415, 413, 0]

theorem paths_eq : openPaths subDepth (top 120) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 120) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 12 15 16 20 23 24 25 28 30 32 33 35 37 41 45 50 54 58 60 62 65 67
  71 74 80 85 87 90 91 94 95 96 98 99 103 104 106 107 110 112 116 118 123 127
  132 135 136 139 140 143 145 148 149 152 156 157 161 163 166 171 174 175 179
  181 185 186 188 189 190 193 194 197 202 204 206 208 212 213 215 216 217 220
  221 222 224 225 226 229 230 231 233 234 238 239 242 245 248 251 253 257 258
  260 261 265 266 269 274 275 278 281 285 290 294 295 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 120) :=
  covered_of_runs_from hV (top_valid 120) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part120
