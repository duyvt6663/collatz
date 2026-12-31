import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 128 of 290 (202 runs). -/

namespace Collatz.Floor43.Part128

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  38, 294, 422, 102, 358, 342, 214, 470, 54, 310, 182, 438, 246, 502, 286, 158, 414, 222, 478, 126,
  382, 1, 257, 129, 385, 65, 321, 193, 449, 33, 161, 417, 97, 353, 225, 481, 17, 273, 145, 401, 81,
  337, 209, 465, 49, 305, 113, 241, 497, 25, 281, 409, 89, 345, 57, 313, 185, 441, 121, 377, 249,
  505, 37, 293, 421, 101, 357, 21, 277, 341, 213, 469, 53, 309, 181, 437, 117, 373, 245, 501, 23,
  279, 55, 311, 183, 119, 375, 143, 399, 79, 335, 207, 463, 111, 367, 239, 319, 191, 447, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  613, 611, 0, 0, 425, 417, 435, 406, 0, 0, 275, 254, 436, 0, 407, 0, 444, 435, 416, 0, 429, 645,
  634, 0, 0, 642, 613, 799, 0, 784, 428, 414, 0, 0, 630, 599, 0, 627, 630, 408, 0, 432, 401, 0,
  436, 460, 408, 0, 0, 618, 607, 0, 454, 411, 245, 0, 270, 0, 238, 243, 428, 0, 435, 982, 0, 989,
  808, 816, 0, 0, 614, 612, 790, 0, 770, 611, 622, 0, 0, 805, 812, 424, 0, 431, 615, 623, 0, 0,
  408, 433, 604, 631, 0, 0, 412, 445, 423, 0, 473, 635, 633, 0, 0, 787, 805, 614, 0, 630, 617, 612,
  0, 0, 444, 440, 234, 0, 252, 412, 433, 0, 0, 816, 825, 619, 0, 606, 615, 599, 0, 0, 436, 438,
  429, 0, 424, 244, 253, 0, 409, 416, 0, 647, 0, 619, 414, 450, 0, 602, 0, 613, 417, 424, 0, 435,
  0, 429, 261, 247, 0, 0, 417, 411, 0, 420, 419, 644, 0, 600, 406, 423, 0, 0, 241, 256, 645, 0,
  618, 816, 796, 0, 0, 402, 433, 600, 0, 638, 609, 0, 622, 418, 413, 0, 419, 0, 424, 255, 237, 0,
  0, 430, 415, 0, 242, 250, 431, 0, 411, 420, 417, 0, 0, 407, 437, 611, 0, 650, 598, 646, 0, 0,
  792, 768, 412, 0, 442, 626, 632, 0, 0, 428, 420, 251, 0, 241, 616, 625, 0, 0, 423, 416, 250, 245,
  0, 0, 411, 417, 414, 0, 440, 602, 647, 0, 0, 428, 418, 427, 427, 0, 0, 245, 244, 610, 628, 0, 0,
  403, 419, 419, 0, 432, 611, 610, 0, 0, 770, 799, 638, 0, 612, 0, 427, 414, 618, 0, 612, 422, 450,
  0, 433, 0, 443, 414, 412, 0, 0, 616, 608, 0, 408, 427, 253, 0, 249]

theorem paths_eq : openPaths subDepth (top 128) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 128) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 7 12 16 18 21 22 25 26 27 29 30 34 35 37 38 41 44 46 50 53 58 62 63
  65 66 67 70 71 72 74 75 76 79 80 81 84 85 89 91 95 98 100 103 104 105 107
  108 109 113 117 121 122 123 125 126 127 131 134 138 141 143 145 149 151 155
  160 163 165 167 169 174 176 177 178 181 183 185 186 188 190 194 199 203 207
  211 213 215 216 217 220 221 222 225 226 230 234 235 239 244 246 249 250 254
  256 261 262 266 269 271 274 275 276 278 281 284 286 290 292 296 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 128) :=
  covered_of_runs_from hV (top_valid 128) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part128
