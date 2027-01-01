import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 162 of 290 (202 runs). -/

namespace Collatz.Floor43.Part162

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  130, 386, 66, 322, 194, 450, 98, 354, 226, 306, 178, 434, 242, 498, 10, 266, 42, 298, 170, 106,
  362, 1, 257, 129, 385, 65, 321, 193, 449, 161, 417, 97, 353, 225, 305, 177, 433, 241, 497, 5,
  261, 133, 389, 69, 325, 197, 453, 293, 165, 421, 229, 485, 13, 269, 141, 397, 77, 333, 205, 461,
  45, 301, 429, 109, 365, 237, 493, 29, 285, 157, 413, 93, 349, 221, 477, 189, 445, 125, 381, 509,
  3, 259, 67, 195, 451, 163, 419, 139, 395, 75, 331, 203, 27, 283, 91, 347, 219, 475, 123, 251, 507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  619, 644, 0, 0, 426, 428, 419, 0, 402, 621, 638, 0, 0, 832, 780, 615, 0, 627, 0, 409, 421, 610,
  0, 674, 425, 421, 0, 413, 0, 439, 449, 411, 0, 0, 630, 607, 0, 434, 437, 239, 0, 243, 241, 251,
  0, 0, 435, 417, 437, 0, 431, 602, 620, 0, 0, 442, 412, 416, 426, 0, 0, 243, 250, 403, 416, 0, 0,
  246, 271, 608, 0, 604, 428, 427, 0, 0, 431, 430, 639, 0, 615, 789, 802, 0, 0, 634, 609, 0, 441,
  422, 255, 0, 237, 417, 449, 0, 0, 619, 606, 426, 0, 422, 0, 408, 428, 419, 0, 420, 613, 627, 0,
  414, 408, 0, 0, 247, 244, 0, 615, 609, 786, 0, 801, 415, 416, 0, 0, 592, 602, 434, 0, 434, 247,
  241, 0, 0, 603, 595, 418, 0, 423, 0, 421, 433, 441, 0, 428, 598, 600, 0, 413, 418, 0, 0, 249,
  245, 608, 624, 0, 0, 812, 801, 774, 0, 815, 951, 981, 0, 0, 425, 417, 626, 0, 605, 781, 784, 0,
  0, 606, 636, 621, 0, 613, 423, 410, 0, 427, 0, 420, 785, 802, 0, 0, 608, 608, 613, 0, 648, 406,
  435, 0, 0, 244, 239, 408, 0, 436, 416, 415, 0, 0, 621, 605, 625, 0, 589, 405, 437, 0, 0, 621,
  617, 823, 0, 772, 250, 0, 247, 407, 454, 0, 0, 610, 633, 443, 0, 422, 0, 440, 410, 412, 0, 409,
  254, 248, 0, 439, 441, 0, 611, 0, 627, 412, 414, 0, 418, 405, 0, 0, 255, 241, 421, 413, 0, 0,
  262, 240, 414, 0, 410, 610, 633, 0, 0, 409, 422, 606, 0, 635, 398, 413, 0, 784, 784, 0, 0, 638,
  600, 613, 0, 622, 446, 421, 0, 423, 0, 414, 0, 617, 606, 420, 0, 414]

theorem paths_eq : openPaths subDepth (top 162) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 162) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 8 10 13 14 15 17 20 23 25 29 31 35 38 43 48 51 52 56 58 63 68 71 73
  77 80 81 82 85 86 89 93 97 98 101 104 107 109 112 118 119 120 122 123 127
  128 131 136 137 140 143 146 148 151 156 157 160 161 162 164 165 166 169 171
  173 174 175 178 179 180 182 184 188 189 190 193 194 195 197 199 204 207 211
  212 213 215 217 221 222 224 227 232 233 236 239 242 246 249 251 253 256 261
  266 270 271 275 278 280 282 283 286 287 288 290 292 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 162) :=
  covered_of_runs_from hV (top_valid 162) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part162
