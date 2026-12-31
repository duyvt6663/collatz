import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 209 of 290 (202 runs). -/

namespace Collatz.Floor43.Part209

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  38, 294, 358, 230, 486, 278, 150, 406, 182, 438, 118, 374, 246, 502, 158, 414, 94, 350, 222, 62,
  318, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 417, 97, 353, 481, 17, 273, 145, 401, 81,
  337, 209, 465, 49, 177, 433, 241, 497, 25, 281, 345, 217, 473, 57, 313, 185, 441, 121, 377, 249,
  505, 37, 293, 357, 229, 485, 277, 149, 405, 213, 469, 53, 309, 181, 437, 117, 373, 245, 501, 215,
  471, 55, 311, 119, 247, 503, 15, 271, 143, 399, 79, 335, 47, 303, 175, 191, 447, 127, 383, 255]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 245, 263, 410, 0, 429, 415, 469, 0, 0, 413, 410, 607, 0, 631, 0, 410, 422, 431, 0, 404, 609,
  612, 0, 0, 626, 620, 414, 0, 414, 421, 411, 0, 0, 606, 614, 784, 0, 784, 657, 598, 0, 0, 409,
  420, 236, 0, 239, 428, 422, 0, 0, 610, 630, 413, 0, 437, 0, 238, 248, 409, 0, 432, 630, 626, 0,
  0, 799, 813, 419, 0, 449, 607, 616, 0, 0, 628, 631, 788, 0, 803, 777, 824, 0, 0, 979, 1011, 407,
  0, 412, 614, 612, 0, 0, 823, 822, 653, 0, 619, 611, 619, 0, 0, 404, 434, 425, 437, 0, 0, 801,
  802, 610, 0, 666, 600, 607, 0, 0, 436, 425, 240, 0, 244, 433, 404, 0, 0, 426, 413, 602, 0, 627,
  421, 512, 0, 618, 0, 641, 415, 420, 0, 239, 252, 0, 0, 413, 402, 258, 241, 0, 0, 408, 444, 479,
  0, 420, 438, 441, 0, 0, 603, 630, 600, 0, 615, 831, 841, 0, 0, 412, 404, 622, 0, 609, 413, 402,
  0, 0, 267, 252, 615, 0, 631, 430, 413, 0, 243, 252, 0, 0, 419, 427, 431, 0, 413, 419, 425, 0, 0,
  607, 601, 417, 434, 0, 0, 414, 413, 653, 0, 614, 407, 0, 412, 250, 236, 0, 0, 405, 411, 247, 0,
  255, 621, 624, 0, 0, 416, 418, 417, 0, 405, 613, 614, 0, 0, 796, 786, 632, 0, 615, 0, 421, 406,
  247, 0, 244, 413, 426, 0, 0, 249, 249, 0, 417, 436, 599, 628, 0, 0, 441, 410, 430, 0, 436, 616,
  597, 0, 0, 784, 793, 610, 0, 609, 624, 609, 0, 0, 423, 414, 0, 417, 434, 606, 0, 625, 429, 433,
  0, 0, 404, 420, 272, 0, 258, 416, 421, 0, 0, 637, 609, 413, 0, 430]

theorem paths_eq : openPaths subDepth (top 209) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 209) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 17 20 22 25 26 29 31 35 36 38 39 40 44 48 52 53 56 60 63 64 67
  68 69 72 73 76 77 78 80 81 82 85 86 87 90 91 94 95 96 98 99 100 104 106
  109 110 111 113 114 115 119 123 127 129 131 133 137 139 145 148 153 156 160
  161 162 164 165 166 169 171 173 175 180 182 184 190 192 195 199 200 202 206
  209 212 217 221 223 227 230 232 235 236 237 239 242 246 251 255 256 260 263
  265 268 269 270 272 273 274 278 281 284 286 290 294 298 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 209) :=
  covered_of_runs_from hV (top_valid 209) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part209
