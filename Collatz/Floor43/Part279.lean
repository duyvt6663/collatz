import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 279 of 290 (202 runs). -/

namespace Collatz.Floor43.Part279

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  38, 294, 102, 230, 486, 22, 150, 406, 182, 438, 118, 374, 246, 502, 158, 414, 94, 350, 478, 62,
  318, 1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 161, 417, 97, 353, 225, 17, 273, 145, 401, 81,
  337, 209, 465, 305, 177, 433, 241, 497, 25, 281, 89, 217, 473, 57, 313, 185, 441, 121, 377, 249,
  505, 37, 293, 101, 229, 485, 21, 149, 405, 213, 469, 53, 309, 181, 437, 117, 373, 245, 501, 215,
  471, 55, 311, 375, 247, 503, 15, 271, 143, 399, 79, 335, 47, 303, 431, 191, 447, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  436, 0, 422, 247, 231, 0, 412, 440, 0, 608, 0, 604, 421, 430, 0, 0, 423, 421, 611, 618, 0, 0,
  444, 410, 412, 0, 424, 611, 656, 0, 0, 620, 612, 426, 0, 408, 638, 640, 0, 0, 781, 799, 250, 0,
  286, 439, 448, 0, 0, 630, 629, 433, 0, 421, 0, 444, 420, 431, 0, 435, 248, 248, 0, 0, 796, 803,
  629, 0, 600, 608, 617, 0, 0, 415, 426, 784, 0, 793, 606, 613, 0, 0, 971, 965, 782, 0, 770, 614,
  630, 0, 0, 447, 443, 607, 0, 617, 821, 799, 0, 0, 431, 414, 605, 0, 630, 435, 431, 0, 610, 0,
  616, 808, 847, 0, 0, 430, 409, 616, 0, 630, 446, 425, 0, 0, 244, 260, 633, 0, 636, 414, 407, 0,
  408, 0, 427, 414, 418, 0, 0, 632, 601, 0, 411, 412, 240, 0, 267, 0, 423, 402, 277, 0, 253, 426,
  0, 440, 0, 630, 618, 401, 0, 421, 844, 788, 0, 0, 611, 606, 657, 0, 622, 428, 411, 0, 0, 247,
  262, 406, 0, 429, 416, 432, 0, 0, 643, 612, 0, 409, 411, 249, 0, 241, 415, 0, 437, 0, 619, 626,
  442, 0, 419, 416, 421, 0, 617, 0, 607, 420, 431, 0, 266, 252, 0, 0, 415, 443, 240, 0, 271, 420,
  432, 0, 0, 422, 428, 618, 0, 605, 614, 618, 0, 0, 438, 425, 619, 0, 663, 788, 759, 0, 248, 0,
  245, 440, 414, 0, 0, 249, 254, 414, 0, 410, 405, 430, 0, 0, 405, 405, 640, 0, 604, 613, 613, 0,
  0, 418, 416, 608, 0, 618, 794, 821, 0, 0, 412, 426, 612, 0, 622, 606, 0, 619, 425, 422, 0, 414,
  0, 418, 259, 0, 252, 456, 427, 0, 0, 633, 612, 426, 0, 421, 0, 427, 414]

theorem paths_eq : openPaths subDepth (top 279) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 279) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 11 13 17 19 23 26 28 31 32 35 37 40 41 44 46 50 53 56 59 64 65 66 68
  69 70 74 75 77 78 79 82 83 84 86 87 88 92 95 96 97 100 102 104 106 110 111
  112 115 117 119 121 126 128 130 134 136 140 143 148 152 157 158 161 162 163
  166 167 168 170 172 177 180 184 185 188 192 196 197 200 202 206 208 214 218
  223 225 227 228 229 233 236 237 238 242 247 251 253 257 260 261 262 266 269
  270 271 274 276 278 279 281 283 287 291 295 296 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 279) :=
  covered_of_runs_from hV (top_valid 279) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part279
