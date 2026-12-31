import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 185 of 290 (174 runs). -/

namespace Collatz.Floor43.Part185

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  161, 417, 97, 353, 481, 17, 273, 401, 81, 337, 49, 305, 177, 433, 113, 369, 241, 497, 133, 389,
  37, 165, 421, 229, 485, 149, 405, 85, 341, 469, 53, 309, 181, 437, 117, 373, 245, 501, 13, 269,
  141, 397, 77, 333, 205, 461, 45, 301, 173, 109, 365, 29, 285, 157, 413, 93, 221, 477, 61, 317,
  189, 445, 125, 381, 253, 509, 83, 339, 179, 435, 115, 371, 243, 11, 267, 139, 395, 203, 459, 299,
  171, 427, 59, 315, 379, 251, 507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 258, 250, 397, 0, 423, 621, 614, 0, 0, 411, 424, 414, 432, 0, 0, 651, 637, 420, 0, 409, 0,
  446, 425, 236, 0, 248, 422, 421, 0, 419, 431, 0, 0, 639, 617, 424, 0, 405, 239, 246, 0, 0, 612,
  621, 803, 0, 788, 436, 413, 0, 0, 610, 625, 434, 424, 0, 0, 229, 268, 423, 432, 0, 626, 0, 630,
  414, 424, 0, 286, 247, 0, 0, 412, 420, 0, 243, 260, 448, 0, 410, 603, 597, 0, 0, 429, 417, 410,
  422, 0, 0, 608, 624, 420, 0, 414, 626, 607, 0, 0, 780, 818, 404, 0, 422, 600, 616, 0, 0, 418,
  414, 245, 0, 255, 420, 423, 0, 0, 610, 644, 796, 0, 769, 631, 621, 0, 0, 595, 608, 433, 0, 422,
  247, 248, 0, 0, 426, 465, 423, 0, 415, 627, 592, 0, 0, 428, 420, 438, 409, 0, 0, 247, 280, 0,
  631, 603, 775, 0, 802, 418, 417, 0, 0, 618, 611, 414, 0, 436, 0, 624, 634, 415, 0, 417, 1001,
  981, 0, 0, 777, 782, 600, 0, 627, 778, 800, 0, 0, 621, 611, 795, 0, 788, 441, 429, 0, 0, 601,
  594, 0, 266, 258, 422, 0, 449, 0, 414, 408, 250, 0, 262, 424, 422, 0, 0, 640, 611, 415, 0, 429,
  0, 638, 616, 798, 0, 786, 438, 428, 0, 0, 614, 626, 0, 616, 624, 433, 0, 426, 0, 405, 422, 406,
  0, 414, 638, 617, 0, 0, 261, 248, 435, 0, 415, 426, 424, 0, 0, 407, 415, 601, 0, 618]

theorem paths_eq : openPaths subDepth (top 185) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 185) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 13 17 20 23 27 30 34 35 38 43 44 45 47 48 52 53 55 60 63 65 67 73
  77 81 82 86 88 92 95 97 100 101 102 105 106 110 114 118 119 120 122 123 124
  127 128 131 136 138 141 142 146 148 154 155 156 158 159 163 164 167 170 173
  174 175 178 179 180 182 183 184 187 188 189 191 192 196 197 201 205 209 214
  215 218 221 222 224 225 229 230 232 233 236 239 242 244 249 252 256 258 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 185) :=
  covered_of_runs_from hV (top_valid 185) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part185
