import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 97 of 290 (174 runs). -/

namespace Collatz.Floor43.Part097

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  69, 197, 453, 37, 293, 165, 421, 229, 485, 21, 277, 149, 85, 341, 13, 141, 397, 205, 461, 109,
  365, 11, 267, 139, 395, 75, 331, 203, 459, 43, 299, 171, 107, 363, 187, 443, 123, 379, 251, 135,
  391, 71, 327, 455, 39, 295, 167, 423, 103, 359, 231, 487, 23, 279, 151, 407, 87, 343, 215, 471,
  55, 311, 183, 439, 375, 247, 503, 15, 271, 143, 399, 79, 335, 207, 463, 175, 431, 111, 367, 239,
  159, 415, 319, 191, 447, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  411, 0, 411, 0, 606, 620, 437, 0, 426, 813, 783, 0, 0, 598, 649, 624, 0, 630, 417, 436, 0, 427,
  421, 0, 0, 627, 606, 423, 0, 418, 615, 615, 0, 0, 436, 427, 420, 420, 0, 0, 245, 272, 426, 429,
  0, 619, 0, 633, 423, 402, 0, 245, 244, 0, 0, 412, 424, 410, 412, 0, 0, 243, 235, 0, 417, 405,
  626, 0, 606, 812, 804, 0, 0, 626, 649, 609, 0, 623, 407, 436, 0, 0, 253, 247, 422, 0, 425, 438,
  424, 0, 0, 635, 630, 412, 0, 418, 0, 405, 403, 242, 0, 247, 408, 415, 0, 0, 242, 238, 428, 0,
  428, 597, 613, 0, 0, 424, 408, 262, 0, 267, 412, 427, 0, 0, 599, 620, 405, 0, 424, 0, 410, 415,
  635, 0, 614, 416, 449, 0, 0, 623, 625, 826, 0, 790, 430, 412, 0, 0, 617, 655, 411, 0, 413, 238,
  269, 0, 0, 421, 416, 601, 0, 610, 790, 803, 0, 0, 639, 623, 802, 0, 791, 968, 956, 0, 0, 781,
  816, 607, 0, 600, 785, 788, 0, 0, 599, 638, 612, 0, 609, 447, 409, 0, 429, 0, 432, 414, 417, 0,
  0, 616, 628, 415, 0, 425, 246, 246, 0, 0, 601, 607, 428, 0, 404, 417, 408, 0, 0, 612, 617, 819,
  0, 816, 599, 601, 0, 407, 422, 0, 0, 254, 239, 429, 0, 409, 641, 644, 0, 0, 429, 428, 245, 0,
  244, 418, 426, 0, 420, 417, 0, 0, 417, 425, 628, 0, 612, 407, 0, 408, 263, 256, 0]

theorem paths_eq : openPaths subDepth (top 97) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 97) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 9 10 13 14 15 17 19 22 26 29 31 35 37 42 45 47 49 55 57 62 66 68
  69 70 73 74 75 77 79 84 87 91 92 95 98 102 107 111 112 116 120 124 125 128
  131 134 136 140 141 143 144 148 149 152 157 159 161 162 163 166 167 168 170
  171 172 175 176 177 179 180 181 184 185 186 188 190 194 196 200 203 208 209
  212 214 218 219 221 222 223 226 231 234 235 239 243 246 250 252 254 257 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 97) :=
  covered_of_runs_from hV (top_valid 97) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part097
