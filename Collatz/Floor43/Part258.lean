import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 258 of 290 (202 runs). -/

namespace Collatz.Floor43.Part258

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  130, 386, 66, 322, 450, 34, 290, 10, 266, 74, 202, 458, 154, 410, 90, 346, 218, 474, 122, 378,
  506, 9, 265, 73, 201, 457, 25, 281, 153, 409, 89, 345, 217, 473, 185, 441, 121, 377, 505, 5, 261,
  133, 389, 69, 325, 197, 37, 293, 165, 421, 101, 357, 229, 485, 277, 149, 405, 213, 469, 53, 309,
  181, 437, 117, 373, 245, 501, 29, 285, 157, 413, 93, 349, 221, 477, 61, 189, 445, 253, 509, 163,
  419, 99, 355, 483, 19, 275, 403, 51, 307, 115, 371, 243, 499, 27, 283, 347, 219, 475, 187, 443]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  252, 0, 261, 405, 421, 0, 0, 608, 678, 408, 0, 421, 0, 427, 408, 410, 0, 410, 267, 237, 0, 420,
  0, 414, 269, 248, 0, 404, 440, 0, 633, 0, 648, 422, 427, 0, 407, 0, 422, 618, 630, 0, 0, 629,
  624, 411, 0, 415, 599, 632, 0, 0, 805, 820, 615, 629, 0, 0, 417, 422, 452, 427, 0, 0, 422, 410,
  246, 0, 239, 404, 0, 430, 0, 642, 608, 421, 0, 438, 250, 0, 270, 457, 418, 0, 0, 424, 425, 611,
  0, 638, 602, 611, 0, 0, 414, 423, 628, 0, 615, 784, 808, 0, 247, 249, 0, 0, 433, 407, 622, 0,
  607, 407, 435, 0, 425, 0, 429, 615, 615, 0, 0, 403, 417, 655, 0, 612, 774, 774, 0, 0, 430, 416,
  626, 0, 624, 416, 441, 0, 795, 0, 780, 611, 616, 0, 0, 958, 991, 803, 0, 833, 625, 603, 0, 0,
  425, 428, 606, 0, 616, 816, 805, 0, 420, 0, 419, 414, 426, 0, 0, 629, 622, 0, 442, 407, 249, 0,
  245, 430, 409, 0, 0, 258, 241, 633, 0, 639, 412, 425, 0, 0, 410, 412, 610, 0, 633, 780, 800, 0,
  0, 616, 630, 794, 815, 0, 0, 627, 597, 620, 0, 683, 411, 416, 0, 0, 248, 263, 420, 0, 419, 405,
  431, 0, 0, 640, 616, 405, 0, 431, 0, 621, 627, 421, 0, 410, 256, 0, 237, 441, 438, 0, 256, 0,
  243, 425, 418, 0, 0, 620, 653, 460, 0, 429, 0, 423, 430, 639, 0, 603, 432, 418, 0, 411, 0, 412,
  0, 427, 406, 629, 0, 635, 645, 0, 630, 808, 780, 0, 0, 425, 412, 641, 0, 611, 0, 241, 235, 410,
  0, 451, 418, 432, 0, 0, 412, 412, 665, 0, 614, 242, 0, 243, 417, 429, 0]

theorem paths_eq : openPaths subDepth (top 258) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 258) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 14 17 21 25 30 32 34 38 40 43 44 47 49 52 53 54 55 59 61 65 69 73
  74 77 81 85 87 89 90 91 95 98 99 100 103 108 110 112 116 118 122 125 126
  127 130 132 134 136 138 140 141 142 145 146 147 149 150 151 155 158 159 160
  162 165 169 170 173 177 182 185 187 191 194 195 196 199 200 201 202 205 206
  207 209 211 216 219 223 224 227 230 233 237 242 247 248 251 254 257 259 263
  266 269 270 272 273 274 277 279 281 285 288 292 294 296 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 258) :=
  covered_of_runs_from hV (top_valid 258) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part258
