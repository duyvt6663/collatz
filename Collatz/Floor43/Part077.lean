import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 77 of 290 (174 runs). -/

namespace Collatz.Floor43.Part077

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 288, 160, 416, 224, 480, 208, 464, 48, 304, 368, 240, 496,
  8, 264, 136, 392, 72, 328, 200, 456, 40, 296, 424, 104, 360, 232, 488, 24, 280, 152, 408, 88,
  344, 216, 472, 184, 440, 120, 376, 504, 300, 172, 428, 236, 492, 156, 412, 92, 348, 220, 60, 316,
  188, 444, 124, 380, 252, 508, 134, 390, 70, 326, 198, 22, 278, 86, 342, 214, 470, 118, 246, 502,
  158, 414, 62, 190, 446, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  608, 624, 0, 0, 800, 791, 421, 0, 438, 609, 598, 0, 0, 416, 424, 274, 0, 257, 647, 635, 0, 0,
  426, 406, 415, 416, 0, 0, 420, 433, 599, 0, 627, 429, 0, 400, 258, 256, 0, 0, 253, 236, 430, 0,
  427, 250, 269, 0, 0, 423, 410, 410, 0, 405, 403, 436, 0, 0, 635, 608, 599, 0, 631, 794, 789, 0,
  0, 794, 810, 963, 0, 963, 433, 412, 0, 0, 617, 632, 843, 0, 796, 635, 641, 0, 0, 612, 607, 445,
  0, 445, 0, 421, 414, 792, 0, 856, 636, 612, 0, 0, 635, 615, 417, 0, 414, 256, 242, 0, 0, 413,
  410, 398, 0, 417, 649, 610, 0, 0, 634, 609, 433, 0, 416, 623, 615, 0, 0, 787, 793, 0, 253, 242,
  427, 0, 414, 622, 609, 0, 0, 413, 414, 434, 426, 0, 419, 426, 0, 0, 421, 428, 607, 0, 606, 415,
  0, 409, 245, 245, 0, 418, 415, 0, 0, 237, 269, 411, 0, 394, 624, 621, 0, 0, 420, 416, 412, 420,
  0, 0, 621, 618, 801, 0, 810, 629, 642, 0, 0, 631, 603, 419, 0, 413, 244, 242, 0, 0, 432, 433,
  498, 0, 405, 246, 261, 0, 0, 410, 422, 643, 0, 624, 402, 417, 0, 0, 628, 611, 409, 0, 422, 778,
  0, 802, 611, 619, 0, 0, 619, 599, 426, 0, 431, 0, 428, 411, 614, 623, 0, 0, 410, 409, 408, 0,
  412, 244, 264, 0, 447, 0, 429, 0, 650, 624, 442, 0, 414, 248, 0, 248, 423, 421, 0]

theorem paths_eq : openPaths subDepth (top 77) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 77) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 9 10 14 18 19 23 25 29 32 35 40 44 49 51 54 58 59 60 62 63 64
  67 68 69 71 72 76 77 78 80 81 82 85 86 89 92 93 95 96 97 100 101 104 109
  111 114 115 118 119 122 124 127 128 131 135 136 140 142 145 149 152 155 159
  164 168 169 173 175 179 180 182 183 184 187 188 191 196 198 202 207 209 211
  215 218 219 221 222 223 226 227 230 233 235 239 242 246 250 251 254 258 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 77) :=
  covered_of_runs_from hV (top_valid 77) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part077
