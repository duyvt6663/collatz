import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 127 of 290 (202 runs). -/

namespace Collatz.Floor43.Part127

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 258, 130, 386, 66, 322, 34, 290, 162, 178, 434, 114, 370, 242, 202, 458, 42, 298, 106, 234,
  490, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 97, 353, 177, 433, 113, 369, 241, 5, 261,
  133, 389, 69, 325, 197, 453, 165, 421, 101, 357, 229, 13, 269, 141, 397, 77, 333, 205, 461, 45,
  301, 173, 429, 365, 237, 493, 29, 285, 157, 413, 93, 349, 221, 477, 61, 317, 445, 125, 381, 3,
  131, 387, 195, 451, 99, 355, 11, 267, 139, 75, 331, 27, 283, 155, 411, 219, 475, 59, 187, 443]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  407, 0, 467, 648, 620, 0, 0, 797, 780, 616, 0, 604, 606, 631, 0, 0, 409, 413, 0, 428, 439, 630,
  0, 605, 420, 417, 0, 0, 435, 428, 264, 0, 251, 429, 432, 0, 0, 604, 605, 407, 0, 438, 0, 438,
  428, 265, 0, 240, 425, 409, 0, 0, 267, 246, 0, 419, 410, 617, 605, 0, 0, 429, 412, 0, 423, 405,
  607, 0, 615, 792, 798, 0, 0, 637, 648, 616, 0, 633, 439, 425, 0, 0, 259, 239, 417, 0, 421, 417,
  433, 0, 0, 622, 595, 422, 0, 413, 0, 416, 410, 296, 0, 255, 403, 422, 0, 0, 264, 242, 432, 0,
  411, 650, 605, 0, 0, 421, 414, 409, 0, 420, 245, 242, 0, 0, 611, 624, 418, 0, 403, 411, 428, 0,
  0, 622, 629, 790, 0, 824, 616, 630, 0, 420, 423, 0, 0, 249, 254, 407, 0, 420, 611, 622, 0, 0,
  407, 441, 0, 433, 426, 618, 0, 605, 794, 784, 0, 0, 611, 608, 820, 0, 805, 989, 1010, 0, 0, 811,
  786, 618, 0, 616, 775, 794, 0, 0, 620, 613, 608, 0, 600, 428, 411, 0, 436, 0, 429, 439, 420, 0,
  0, 599, 636, 619, 0, 622, 408, 421, 0, 0, 642, 641, 796, 0, 778, 443, 425, 0, 0, 617, 656, 412,
  0, 413, 253, 249, 0, 0, 596, 611, 412, 0, 423, 0, 430, 424, 242, 0, 235, 413, 411, 0, 427, 441,
  0, 605, 0, 642, 434, 424, 0, 249, 242, 0, 0, 427, 444, 409, 411, 0, 0, 247, 242, 400, 0, 425,
  606, 629, 0, 0, 415, 405, 424, 438, 0, 0, 248, 260, 807, 786, 0, 0, 603, 626, 614, 0, 620, 403,
  410, 0, 427, 417, 0, 0, 607, 616, 418, 0, 433, 0, 600, 602, 441, 0, 441]

theorem paths_eq : openPaths subDepth (top 127) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 127) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 7 8 9 11 12 13 17 20 23 25 29 33 37 38 41 44 48 53 57 58 62 65 68
  69 70 73 74 75 77 79 84 87 91 92 95 98 102 107 111 112 116 119 124 125 128
  130 134 135 137 138 139 142 147 150 151 155 158 161 162 163 166 167 168 170
  171 172 175 176 177 179 180 181 184 185 186 188 190 194 196 200 201 203 205
  209 210 212 213 217 218 221 226 227 230 233 237 240 243 245 247 253 255 260
  264 265 269 271 276 277 280 281 282 284 286 289 293 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 127) :=
  covered_of_runs_from hV (top_valid 127) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part127
