import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 63 of 290 (174 runs). -/

namespace Collatz.Floor43.Part063

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  133, 389, 69, 325, 197, 37, 293, 13, 269, 333, 205, 461, 157, 413, 93, 349, 221, 477, 125, 381,
  253, 3, 259, 131, 387, 67, 323, 195, 451, 35, 291, 355, 227, 483, 51, 307, 435, 115, 371, 7, 263,
  135, 391, 71, 327, 199, 455, 39, 295, 423, 103, 359, 87, 343, 183, 439, 119, 375, 503, 15, 271,
  143, 399, 79, 335, 207, 463, 47, 175, 431, 111, 367, 239, 495, 31, 287, 159, 415, 95, 351, 223,
  479, 63, 319, 127, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  425, 425, 0, 0, 242, 260, 404, 0, 410, 668, 597, 0, 0, 409, 407, 247, 238, 0, 0, 435, 412, 240,
  244, 0, 0, 434, 449, 421, 0, 410, 415, 412, 0, 0, 647, 611, 629, 601, 0, 0, 457, 414, 447, 0,
  430, 610, 639, 0, 0, 783, 803, 621, 0, 621, 0, 408, 408, 598, 0, 607, 430, 421, 0, 411, 0, 423,
  621, 613, 0, 0, 424, 414, 242, 0, 238, 609, 621, 0, 0, 811, 758, 412, 0, 431, 625, 603, 0, 0,
  247, 254, 413, 0, 414, 430, 421, 0, 0, 427, 446, 615, 0, 608, 622, 0, 595, 420, 416, 0, 400, 0,
  422, 234, 246, 0, 0, 419, 427, 602, 609, 0, 0, 433, 433, 615, 0, 602, 801, 778, 0, 0, 428, 425,
  629, 0, 621, 405, 416, 0, 0, 252, 257, 596, 0, 662, 436, 451, 0, 428, 0, 416, 239, 238, 0, 0,
  411, 415, 425, 0, 411, 261, 244, 0, 252, 0, 237, 445, 422, 0, 0, 603, 602, 414, 0, 417, 0, 427,
  408, 962, 0, 1010, 769, 826, 0, 0, 645, 613, 809, 0, 785, 606, 608, 0, 0, 783, 781, 419, 0, 425,
  621, 615, 0, 0, 408, 420, 613, 626, 0, 0, 411, 440, 435, 0, 413, 606, 627, 0, 0, 783, 824, 619,
  0, 621, 616, 606, 0, 0, 423, 444, 261, 0, 268, 432, 428, 0, 0, 811, 796, 600, 0, 645, 633, 616,
  0, 0, 406, 422, 429, 0, 418, 242, 244, 0, 409, 432, 0, 620, 0, 614, 424, 427, 0]

theorem paths_eq : openPaths subDepth (top 63) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 63) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 10 14 19 22 27 30 34 35 36 37 41 44 46 49 50 51 53 56 59 61 65 67 71
  75 76 79 80 81 84 85 90 93 97 99 101 102 104 106 110 115 117 118 122 125
  126 127 130 132 134 136 141 143 145 149 154 156 160 165 169 170 173 176 177
  179 180 181 184 185 186 188 189 190 193 194 195 198 199 203 205 209 212 214
  217 218 219 221 222 223 227 231 235 236 237 239 240 241 245 248 252 255 257
  259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 63) :=
  covered_of_runs_from hV (top_valid 63) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part063
