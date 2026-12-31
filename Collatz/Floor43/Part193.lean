import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 193 of 290 (202 runs). -/

namespace Collatz.Floor43.Part193

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  264, 136, 392, 200, 456, 24, 280, 152, 408, 88, 344, 216, 472, 56, 312, 184, 120, 376, 4, 260,
  388, 68, 324, 196, 452, 36, 292, 164, 420, 100, 356, 228, 484, 148, 404, 84, 340, 468, 52, 308,
  180, 436, 116, 372, 244, 500, 28, 284, 156, 412, 92, 348, 220, 476, 188, 444, 124, 380, 252, 34,
  290, 162, 98, 354, 82, 210, 466, 50, 306, 178, 434, 242, 498, 26, 154, 410, 218, 474, 122, 378,
  1, 257, 129, 65, 321, 225, 481, 265, 137, 393, 201, 457, 25, 281, 153, 409, 89, 345, 57, 313, 185]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  423, 0, 422, 405, 423, 0, 0, 612, 616, 0, 418, 421, 244, 0, 238, 429, 0, 408, 603, 642, 0, 0,
  811, 838, 623, 0, 618, 626, 612, 0, 0, 423, 417, 240, 0, 252, 408, 446, 0, 0, 411, 410, 656, 0,
  602, 428, 426, 0, 423, 0, 409, 242, 244, 0, 613, 623, 0, 0, 409, 399, 403, 428, 0, 0, 803, 781,
  616, 0, 617, 607, 623, 0, 0, 422, 431, 409, 0, 409, 630, 604, 0, 0, 798, 795, 608, 0, 636, 809,
  790, 0, 0, 963, 1024, 780, 0, 794, 624, 615, 0, 245, 244, 0, 0, 422, 418, 634, 0, 623, 406, 408,
  0, 432, 0, 410, 625, 605, 0, 0, 418, 413, 622, 0, 628, 801, 841, 0, 0, 410, 436, 654, 0, 632,
  421, 436, 0, 0, 259, 249, 406, 425, 0, 0, 249, 240, 613, 0, 623, 439, 407, 0, 0, 411, 437, 646,
  0, 649, 796, 808, 0, 0, 607, 646, 0, 406, 434, 248, 0, 272, 424, 404, 0, 0, 619, 632, 406, 0,
  402, 438, 436, 0, 0, 633, 607, 422, 0, 428, 0, 408, 421, 239, 0, 243, 418, 418, 0, 610, 0, 638,
  449, 427, 0, 0, 768, 790, 606, 0, 611, 633, 614, 0, 0, 412, 425, 0, 421, 419, 623, 0, 609, 0,
  417, 445, 608, 631, 0, 0, 414, 436, 0, 248, 244, 431, 0, 427, 0, 409, 423, 246, 0, 257, 415, 431,
  0, 0, 618, 612, 444, 0, 426, 0, 414, 437, 241, 0, 255, 427, 0, 413, 249, 255, 0, 421, 414, 0, 0,
  437, 431, 595, 0, 642, 417, 0, 418, 243, 246, 0, 430, 411, 0, 0, 597, 619, 784, 0, 792, 618, 622,
  0, 0, 625, 611, 431, 0, 412, 434, 0, 461, 638, 628, 0, 0, 432, 417]

theorem paths_eq : openPaths subDepth (top 193) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 193) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 8 11 15 18 19 22 23 24 26 27 28 32 36 40 42 44 46 50 54 55 59 61 64
  65 66 68 69 70 74 77 79 82 83 84 86 87 88 91 92 93 95 96 97 103 105 107
  109 113 115 119 122 123 124 127 129 131 133 138 143 146 148 152 155 156 157
  160 161 164 168 172 173 176 178 182 185 188 192 195 197 199 202 203 204 206
  207 208 212 215 218 221 223 227 231 235 239 244 245 248 251 255 259 265 267
  269 272 276 280 281 282 284 285 286 289 290 293 296 298 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 193) :=
  covered_of_runs_from hV (top_valid 193) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part193
