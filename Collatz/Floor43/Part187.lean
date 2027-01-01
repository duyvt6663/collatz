import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 187 of 290 (202 runs). -/

namespace Collatz.Floor43.Part187

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  128, 384, 64, 320, 192, 32, 288, 8, 264, 328, 200, 456, 152, 408, 88, 344, 216, 472, 120, 376,
  248, 2, 258, 130, 386, 66, 322, 194, 450, 34, 290, 418, 98, 354, 10, 266, 138, 394, 74, 330, 202,
  458, 42, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346, 218, 474, 58, 314, 122, 250,
  506, 46, 302, 430, 110, 366, 30, 286, 350, 222, 478, 62, 318, 190, 446, 126, 382, 254, 510, 135,
  391, 295, 167, 423, 231, 487, 47, 303, 431, 111, 367, 351, 223, 479, 63, 319, 191, 447, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  430, 0, 429, 255, 243, 0, 0, 402, 427, 622, 0, 622, 434, 424, 0, 256, 0, 263, 418, 407, 0, 239,
  0, 250, 406, 425, 0, 0, 409, 423, 406, 0, 426, 619, 625, 0, 657, 0, 632, 438, 408, 0, 0, 435,
  424, 604, 0, 615, 786, 781, 0, 0, 613, 598, 413, 414, 0, 0, 606, 607, 423, 0, 414, 619, 0, 620,
  428, 416, 0, 0, 628, 630, 840, 0, 801, 416, 400, 0, 0, 630, 616, 417, 0, 463, 241, 246, 0, 0,
  616, 606, 402, 0, 448, 0, 415, 406, 247, 0, 248, 406, 409, 0, 0, 970, 965, 813, 0, 816, 603, 613,
  0, 0, 806, 791, 616, 0, 631, 822, 781, 0, 0, 432, 411, 627, 0, 619, 419, 406, 0, 589, 0, 638,
  415, 420, 0, 0, 430, 410, 623, 0, 602, 835, 784, 0, 0, 632, 612, 637, 0, 619, 407, 417, 0, 0,
  245, 238, 418, 0, 426, 819, 800, 0, 0, 603, 613, 636, 0, 612, 413, 458, 0, 0, 414, 414, 250, 0,
  250, 406, 0, 425, 0, 628, 639, 421, 0, 417, 0, 639, 600, 443, 0, 415, 0, 402, 450, 253, 0, 258,
  411, 410, 0, 243, 248, 0, 0, 407, 402, 416, 0, 408, 409, 434, 0, 0, 603, 667, 619, 0, 595, 783,
  798, 0, 0, 428, 425, 610, 0, 613, 406, 411, 0, 0, 277, 243, 604, 0, 607, 417, 413, 0, 238, 252,
  0, 0, 453, 418, 0, 405, 425, 412, 0, 414, 634, 609, 0, 422, 407, 0, 0, 250, 242, 615, 0, 643,
  426, 468, 0, 424, 0, 449, 256, 250, 0, 0, 435, 428, 418, 419, 0, 0, 416, 427, 643, 0, 612, 638,
  616, 0, 0, 811, 786, 427, 0, 405, 642, 607, 0, 623, 645, 0, 0, 411, 417]

theorem paths_eq : openPaths subDepth (top 187) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 187) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 18 23 28 30 33 34 36 38 40 44 47 48 49 52 53 55 59 62 65 67 71
  72 74 75 79 80 83 88 89 92 95 99 103 104 105 107 108 109 112 113 114 116
  117 118 121 123 125 127 131 133 137 140 141 142 145 146 147 149 151 156 159
  160 163 164 165 167 169 173 177 181 182 185 188 191 194 198 202 207 210 214
  215 216 218 219 220 223 225 227 229 234 236 238 244 247 249 252 253 256 261
  263 265 269 274 276 280 282 284 285 286 289 290 291 294 295 297 298 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 187) :=
  covered_of_runs_from hV (top_valid 187) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part187
