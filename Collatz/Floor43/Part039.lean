import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 39 of 290 (202 runs). -/

namespace Collatz.Floor43.Part039

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  80, 336, 176, 432, 112, 368, 496, 8, 264, 136, 392, 200, 456, 40, 168, 424, 56, 312, 120, 248,
  504, 65, 321, 449, 33, 289, 161, 417, 97, 353, 17, 145, 401, 209, 465, 9, 265, 393, 73, 329, 233,
  489, 3, 259, 323, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 147, 403, 83, 339,
  211, 467, 51, 307, 179, 435, 115, 371, 243, 11, 267, 139, 395, 75, 331, 203, 459, 43, 299, 107,
  235, 491, 7, 263, 135, 391, 71, 327, 199, 455, 39, 167, 423, 231, 487, 55, 311, 119, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  407, 433, 0, 0, 238, 238, 236, 239, 0, 0, 421, 413, 610, 0, 606, 424, 433, 0, 426, 0, 414, 789,
  790, 0, 0, 635, 602, 621, 0, 632, 433, 427, 0, 424, 442, 0, 0, 610, 612, 429, 0, 440, 0, 599,
  629, 418, 0, 418, 411, 427, 0, 0, 246, 247, 0, 421, 425, 631, 605, 0, 0, 412, 423, 663, 609, 0,
  0, 411, 417, 442, 417, 0, 0, 618, 617, 411, 0, 431, 615, 613, 0, 0, 794, 794, 414, 0, 421, 607,
  621, 0, 421, 440, 0, 618, 0, 631, 428, 405, 0, 262, 241, 0, 0, 428, 451, 0, 638, 603, 416, 0,
  408, 0, 413, 417, 243, 0, 251, 414, 430, 0, 246, 245, 0, 0, 412, 436, 0, 257, 267, 421, 0, 452,
  407, 421, 0, 0, 415, 466, 626, 0, 636, 631, 602, 0, 0, 783, 765, 400, 0, 417, 599, 609, 0, 0,
  406, 425, 249, 0, 259, 653, 605, 0, 0, 430, 416, 791, 0, 800, 610, 632, 0, 0, 610, 661, 418, 0,
  426, 792, 812, 0, 0, 606, 619, 987, 0, 978, 781, 799, 0, 0, 615, 616, 419, 0, 431, 603, 607, 0,
  0, 828, 792, 429, 0, 424, 624, 637, 0, 0, 431, 428, 653, 638, 0, 0, 428, 430, 243, 0, 257, 420,
  407, 0, 0, 769, 794, 631, 0, 640, 637, 619, 0, 0, 418, 418, 405, 0, 411, 250, 252, 0, 432, 419,
  0, 645, 0, 644, 413, 426, 0, 815, 0, 785, 607, 615, 0, 0, 599, 618, 428, 0, 413, 251, 236, 0, 0,
  427, 414, 436, 0, 416, 623, 586, 0, 0, 419, 441, 613, 608, 0, 0, 414, 404, 0, 247, 253, 442, 0,
  405, 437, 0, 410, 253, 260, 0, 443, 404, 0, 622, 0, 615, 427, 417, 0]

theorem paths_eq : openPaths subDepth (top 39) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 39) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 11 14 16 20 21 22 25 26 27 29 31 34 38 41 44 47 49 55 57 58 62 64 68
  70 74 77 79 82 83 84 87 88 91 95 97 103 106 107 110 113 117 121 127 131 133
  137 140 141 142 145 146 147 150 151 155 159 160 164 165 167 168 169 172 173
  176 177 178 181 182 183 185 186 187 190 191 194 196 199 200 201 204 205 209
  211 215 219 223 224 225 227 228 229 233 236 240 243 245 247 249 251 252 253
  256 257 260 265 267 270 271 275 277 281 285 288 292 297 299 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 39) :=
  covered_of_runs_from hV (top_valid 39) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part039
