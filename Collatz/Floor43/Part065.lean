import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 65 of 290 (174 runs). -/

namespace Collatz.Floor43.Part065

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  257, 129, 385, 193, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 273, 337, 209, 465, 177, 433,
  9, 265, 393, 73, 329, 201, 457, 41, 297, 169, 425, 105, 361, 233, 489, 153, 409, 89, 345, 473,
  57, 313, 185, 441, 121, 377, 249, 505, 269, 141, 397, 205, 461, 29, 285, 157, 413, 93, 349, 221,
  477, 61, 317, 189, 125, 381, 39, 295, 167, 103, 359, 87, 215, 471, 55, 311, 183, 439, 247, 503,
  31, 159, 415, 223, 479, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  422, 406, 0, 0, 411, 422, 614, 0, 616, 444, 0, 430, 243, 263, 0, 0, 406, 421, 250, 0, 251, 618,
  634, 0, 0, 421, 410, 412, 0, 416, 639, 606, 0, 0, 798, 827, 599, 0, 604, 245, 268, 0, 0, 407,
  418, 425, 0, 425, 440, 423, 0, 0, 607, 641, 0, 247, 248, 425, 0, 428, 0, 603, 618, 413, 0, 434,
  0, 419, 410, 796, 0, 824, 596, 620, 0, 0, 632, 642, 418, 0, 422, 428, 470, 0, 0, 599, 591, 777,
  0, 784, 608, 633, 0, 0, 791, 805, 1001, 0, 982, 780, 777, 0, 0, 613, 618, 0, 251, 251, 408, 0,
  413, 642, 653, 0, 0, 429, 419, 422, 433, 0, 0, 607, 618, 407, 0, 405, 622, 610, 0, 0, 808, 770,
  435, 0, 428, 650, 626, 0, 0, 411, 416, 274, 0, 246, 452, 419, 0, 0, 421, 436, 631, 0, 605, 420,
  0, 421, 240, 252, 0, 435, 424, 0, 0, 619, 627, 814, 0, 805, 603, 626, 0, 0, 648, 631, 429, 0,
  415, 244, 256, 0, 0, 412, 438, 420, 0, 414, 630, 643, 0, 0, 435, 419, 419, 414, 0, 0, 246, 237,
  0, 438, 422, 662, 0, 603, 432, 411, 0, 425, 0, 436, 260, 254, 0, 0, 426, 413, 618, 610, 0, 0,
  415, 411, 793, 0, 790, 621, 641, 0, 0, 613, 635, 429, 0, 421, 426, 0, 432, 616, 639, 0, 413, 0,
  450, 0, 622, 610, 412, 0, 425, 237, 0, 257, 426, 418, 0, 447, 0, 451, 248, 244, 0]

theorem paths_eq : openPaths subDepth (top 65) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 65) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 11 16 20 22 26 29 31 34 35 36 38 43 45 48 52 53 57 61 62 65 68 69
  71 72 73 76 77 80 82 86 87 89 90 91 94 95 96 98 99 100 103 104 108 111 112
  116 118 122 125 127 130 131 132 135 136 140 144 148 150 152 155 159 163 164
  165 167 168 169 172 173 176 181 183 186 187 191 193 199 201 203 205 209 214
  216 217 221 222 224 225 226 229 230 233 236 238 242 245 248 252 255 259 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 65) :=
  covered_of_runs_from hV (top_valid 65) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part065
