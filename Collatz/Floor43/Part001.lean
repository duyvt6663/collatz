import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 1 of 290 (174 runs). -/

namespace Collatz.Floor43.Part001

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  33, 161, 417, 225, 481, 81, 337, 465, 49, 305, 177, 433, 113, 369, 25, 281, 409, 89, 345, 249,
  505, 259, 131, 387, 67, 323, 195, 451, 35, 291, 163, 419, 99, 355, 227, 483, 19, 275, 339, 211,
  467, 51, 307, 179, 435, 115, 371, 243, 499, 139, 395, 75, 331, 203, 43, 299, 27, 283, 155, 411,
  91, 347, 219, 475, 59, 315, 123, 251, 507, 7, 263, 135, 71, 327, 23, 279, 151, 407, 87, 343, 215,
  471, 55, 183, 439, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  408, 0, 422, 0, 616, 604, 431, 0, 409, 234, 0, 255, 410, 443, 0, 619, 0, 611, 411, 430, 0, 451,
  0, 420, 641, 606, 0, 0, 433, 409, 619, 0, 622, 802, 773, 0, 0, 423, 429, 599, 0, 618, 612, 610,
  0, 0, 428, 426, 424, 410, 0, 0, 244, 243, 402, 0, 413, 245, 0, 258, 429, 423, 0, 414, 403, 0, 0,
  414, 426, 613, 0, 614, 637, 612, 0, 0, 419, 419, 622, 0, 607, 778, 807, 0, 0, 794, 804, 604, 0,
  616, 630, 614, 0, 0, 421, 421, 791, 0, 802, 620, 628, 0, 0, 963, 1004, 831, 0, 789, 246, 256, 0,
  0, 455, 427, 415, 0, 420, 409, 417, 0, 0, 610, 618, 607, 0, 600, 809, 782, 0, 0, 414, 433, 620,
  0, 612, 430, 426, 0, 0, 227, 256, 629, 0, 618, 415, 416, 0, 438, 417, 0, 0, 246, 247, 413, 0,
  429, 645, 610, 0, 0, 442, 421, 237, 257, 0, 0, 452, 423, 598, 0, 649, 425, 443, 0, 0, 257, 274,
  420, 0, 404, 765, 796, 0, 0, 609, 679, 612, 0, 611, 407, 462, 0, 0, 427, 441, 257, 0, 252, 415,
  0, 423, 0, 629, 612, 418, 0, 405, 419, 408, 0, 0, 619, 606, 413, 0, 418, 0, 423, 413, 242, 0,
  260, 0, 790, 805, 617, 0, 605, 638, 614, 0, 0, 427, 430, 264, 0, 255, 429, 419, 0, 0, 411, 419,
  606, 0, 646, 418, 416, 0, 631, 0, 610, 420, 419, 0, 246, 241, 0, 0, 413, 443]

theorem paths_eq : openPaths subDepth (top 1) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 1) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 12 15 17 19 23 25 29 32 33 34 37 39 41 42 43 47 49 54 59 63 67 69
  71 72 73 77 80 81 82 85 86 87 89 90 91 95 96 98 99 100 103 104 105 107 109
  114 117 121 122 123 125 126 127 130 132 134 136 141 143 145 148 153 156 157
  161 166 168 170 172 177 180 181 184 185 186 188 190 194 198 202 203 206 208
  212 215 218 223 224 225 227 228 229 233 237 241 243 245 247 251 253 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 1) :=
  covered_of_runs_from hV (top_valid 1) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part001
