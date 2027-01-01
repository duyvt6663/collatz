import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 104 of 290 (202 runs). -/

namespace Collatz.Floor43.Part104

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  134, 390, 38, 166, 422, 230, 486, 46, 302, 174, 110, 366, 94, 222, 478, 62, 318, 190, 446, 254,
  510, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 97, 353, 9, 265, 137, 393, 73, 329, 201,
  457, 297, 169, 425, 105, 361, 233, 489, 25, 281, 153, 409, 89, 345, 217, 473, 57, 313, 377, 249,
  505, 45, 301, 173, 109, 365, 29, 285, 93, 221, 477, 61, 317, 189, 445, 125, 381, 253, 509, 7,
  263, 71, 199, 455, 151, 407, 87, 343, 215, 471, 119, 375, 503, 31, 287, 63, 319, 447, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  426, 0, 423, 235, 250, 0, 422, 0, 409, 0, 635, 603, 431, 0, 416, 240, 0, 249, 417, 411, 0, 0,
  427, 426, 620, 0, 625, 418, 428, 0, 411, 0, 414, 239, 238, 0, 0, 428, 433, 618, 621, 0, 0, 409,
  437, 800, 0, 791, 617, 624, 0, 0, 646, 606, 410, 0, 406, 397, 0, 417, 610, 626, 0, 0, 426, 408,
  614, 0, 639, 820, 785, 0, 0, 613, 599, 600, 0, 630, 432, 417, 0, 0, 245, 238, 418, 0, 410, 416,
  406, 0, 0, 619, 620, 413, 0, 430, 0, 420, 435, 251, 0, 244, 791, 813, 0, 0, 993, 989, 775, 0,
  803, 642, 626, 0, 0, 806, 846, 631, 0, 618, 622, 632, 0, 0, 424, 412, 458, 402, 0, 0, 413, 425,
  611, 0, 609, 638, 617, 0, 0, 431, 457, 609, 0, 659, 767, 793, 0, 0, 408, 415, 634, 0, 609, 421,
  430, 0, 0, 257, 256, 603, 0, 606, 792, 810, 0, 0, 425, 426, 618, 0, 608, 256, 257, 0, 0, 412,
  424, 423, 0, 411, 423, 422, 0, 0, 631, 599, 419, 427, 0, 0, 641, 621, 411, 0, 419, 0, 427, 409,
  237, 0, 248, 407, 0, 442, 266, 256, 0, 412, 439, 0, 645, 0, 609, 432, 407, 0, 0, 793, 847, 628,
  0, 619, 612, 629, 0, 0, 419, 406, 257, 0, 254, 414, 435, 0, 0, 422, 425, 610, 0, 619, 0, 405,
  410, 239, 0, 241, 410, 0, 419, 0, 630, 612, 411, 0, 436, 0, 431, 401, 609, 0, 636, 617, 640, 0,
  0, 416, 429, 604, 0, 622, 787, 769, 0, 612, 0, 644, 408, 438, 0, 415, 0, 411, 0, 422, 430, 247,
  0, 250, 637, 634, 0, 0, 425, 421, 438, 454, 0, 0, 237, 262, 412, 0, 426]

theorem paths_eq : openPaths subDepth (top 104) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 104) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 10 11 14 18 22 24 26 28 32 37 39 40 44 45 47 48 49 52 53 56 59 61 65
  68 69 70 73 74 75 77 79 84 87 91 92 95 98 102 103 106 107 108 110 111 112
  115 116 117 119 120 121 125 127 131 134 135 136 140 143 144 145 148 150 152
  154 159 161 162 163 166 168 170 175 177 180 184 185 187 191 194 197 201 205
  210 212 214 217 218 219 221 222 223 227 231 235 237 239 242 246 250 251 254
  257 260 261 262 266 269 270 271 273 275 277 281 284 288 289 293 295 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 104) :=
  covered_of_runs_from hV (top_valid 104) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part104
