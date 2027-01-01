import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 111 of 290 (202 runs). -/

namespace Collatz.Floor43.Part111

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  260, 132, 388, 164, 420, 100, 356, 228, 484, 20, 276, 340, 212, 468, 140, 396, 76, 332, 204, 44,
  300, 197, 453, 37, 293, 101, 229, 485, 173, 429, 109, 365, 237, 29, 285, 157, 61, 317, 125, 381,
  253, 509, 259, 131, 387, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 339, 211, 467,
  7, 263, 327, 199, 455, 39, 295, 167, 423, 103, 359, 231, 487, 15, 271, 143, 399, 79, 335, 463,
  47, 303, 175, 431, 111, 367, 239, 495, 31, 159, 415, 223, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  411, 413, 0, 0, 430, 428, 608, 0, 611, 613, 619, 0, 0, 421, 404, 417, 0, 430, 626, 625, 0, 0,
  801, 786, 603, 0, 617, 248, 247, 0, 0, 413, 415, 425, 0, 423, 425, 418, 0, 0, 612, 613, 418, 433,
  0, 0, 241, 264, 431, 0, 443, 619, 629, 0, 0, 418, 412, 239, 252, 0, 0, 418, 432, 404, 407, 0, 0,
  244, 260, 424, 0, 423, 240, 244, 0, 450, 419, 0, 631, 0, 604, 407, 413, 0, 431, 431, 0, 0, 235,
  236, 406, 0, 432, 610, 612, 0, 0, 406, 434, 412, 410, 0, 0, 615, 609, 424, 0, 424, 653, 0, 611,
  417, 428, 0, 792, 784, 0, 0, 614, 621, 606, 0, 619, 429, 418, 0, 436, 0, 416, 417, 450, 0, 0,
  640, 644, 0, 416, 424, 246, 0, 250, 426, 422, 0, 0, 255, 267, 621, 0, 609, 416, 439, 0, 0, 411,
  423, 600, 0, 620, 798, 793, 0, 0, 607, 606, 253, 0, 251, 418, 415, 0, 0, 426, 411, 411, 0, 410,
  621, 638, 0, 245, 0, 247, 453, 420, 0, 0, 416, 425, 449, 0, 416, 597, 631, 0, 0, 623, 641, 799,
  0, 799, 410, 426, 0, 0, 620, 609, 429, 0, 421, 253, 245, 0, 0, 624, 617, 426, 0, 430, 0, 420,
  421, 640, 0, 635, 788, 783, 0, 0, 614, 611, 609, 0, 605, 428, 444, 0, 440, 0, 415, 598, 614, 0,
  0, 790, 808, 838, 0, 787, 964, 974, 0, 0, 443, 410, 639, 0, 624, 780, 780, 0, 0, 617, 631, 412,
  0, 412, 0, 644, 609, 424, 0, 420, 254, 0, 250, 406, 407, 0, 0, 242, 235, 416, 0, 420, 408, 410,
  0, 0, 621, 610, 615, 0, 614, 409, 436, 0, 0, 639, 593, 803, 0, 775]

theorem paths_eq : openPaths subDepth (top 111) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 111) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 9 10 14 17 19 22 23 24 26 31 33 36 40 41 43 48 51 52 56 61 63 68
  72 76 80 82 85 90 93 94 98 100 104 107 110 112 114 115 118 119 120 122 124
  128 130 134 137 141 146 149 151 155 158 159 160 163 164 168 172 174 177 178
  183 187 189 192 193 196 197 198 200 201 205 206 209 214 215 218 221 224 225
  226 229 230 231 233 235 239 241 244 245 246 248 249 250 253 255 257 258 259
  262 263 266 269 272 276 281 285 289 290 291 293 295 299 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 111) :=
  covered_of_runs_from hV (top_valid 111) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part111
