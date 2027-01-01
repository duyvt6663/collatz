import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 204 of 290 (174 runs). -/

namespace Collatz.Floor43.Part204

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  129, 385, 65, 321, 449, 17, 273, 145, 401, 81, 337, 209, 465, 49, 305, 369, 241, 497, 5, 133,
  389, 197, 453, 101, 357, 21, 277, 149, 405, 85, 341, 213, 469, 53, 309, 437, 117, 373, 13, 269,
  141, 77, 333, 45, 301, 173, 429, 109, 365, 237, 493, 29, 285, 157, 413, 93, 349, 221, 477, 61,
  189, 445, 125, 381, 253, 509, 147, 403, 83, 339, 211, 51, 307, 267, 139, 395, 171, 427, 107, 363,
  235, 491, 27, 283, 347, 219, 475]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 263, 258, 415, 0, 430, 624, 646, 0, 0, 424, 417, 437, 415, 0, 431, 408, 0, 0, 641, 631, 430,
  0, 433, 245, 264, 0, 0, 619, 605, 770, 0, 783, 425, 426, 0, 0, 637, 629, 238, 0, 263, 412, 406,
  0, 0, 426, 408, 435, 0, 422, 617, 612, 0, 427, 413, 0, 631, 0, 611, 421, 403, 0, 248, 240, 0, 0,
  425, 439, 415, 437, 0, 0, 254, 245, 0, 602, 611, 422, 0, 434, 631, 617, 0, 0, 784, 766, 426, 0,
  401, 637, 603, 0, 0, 423, 424, 240, 0, 253, 622, 632, 0, 0, 412, 423, 441, 433, 0, 0, 246, 247,
  431, 0, 427, 431, 0, 409, 630, 637, 0, 0, 399, 415, 410, 421, 0, 0, 267, 251, 0, 613, 624, 420,
  0, 416, 252, 267, 0, 0, 424, 409, 779, 0, 789, 628, 605, 0, 0, 633, 615, 421, 0, 431, 1047, 967,
  0, 0, 784, 792, 612, 0, 598, 779, 777, 0, 0, 616, 611, 813, 0, 788, 462, 427, 0, 0, 614, 617,
  430, 0, 426, 0, 617, 610, 406, 0, 423, 409, 422, 0, 0, 636, 626, 782, 0, 773, 626, 626, 0, 0,
  416, 424, 254, 0, 268, 431, 425, 0, 0, 619, 623, 409, 0, 426, 0, 248, 250, 415, 0, 402, 0, 425,
  478, 409, 0, 414, 600, 620, 0, 0, 614, 634, 414, 0, 419, 437, 409, 0, 0, 612, 616, 820, 0, 772,
  627, 625, 0, 0, 251, 255, 415, 0, 416, 425, 418, 0, 0, 414, 400, 619, 0, 618]

theorem paths_eq : openPaths subDepth (top 204) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 204) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 13 16 20 23 28 29 30 32 33 37 38 42 46 48 51 52 55 59 61 67 69 74
  77 80 82 85 86 87 90 91 95 99 100 104 106 111 114 117 118 122 124 130 131
  134 139 141 143 144 145 148 149 152 153 154 157 158 159 161 162 163 166 167
  168 170 171 175 176 179 182 185 187 191 192 194 195 196 200 204 208 209 212
  216 220 222 225 226 229 230 233 235 239 240 242 243 244 249 252 256 258 260
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 204) :=
  covered_of_runs_from hV (top_valid 204) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part204
