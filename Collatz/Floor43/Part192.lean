import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 192 of 290 (202 runs). -/

namespace Collatz.Floor43.Part192

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 400, 80, 336, 208, 464, 48, 304, 432, 112, 368, 8, 264, 136, 72, 328, 40, 296, 168,
  424, 104, 360, 232, 488, 24, 280, 152, 408, 88, 344, 216, 472, 56, 184, 440, 120, 376, 248, 504,
  12, 268, 140, 396, 76, 332, 204, 460, 44, 300, 364, 236, 492, 60, 316, 444, 124, 380, 262, 134,
  390, 166, 422, 102, 358, 230, 486, 22, 278, 342, 214, 470, 142, 398, 78, 334, 206, 46, 302, 149,
  405, 309, 181, 437, 245, 501, 13, 269, 77, 333, 205, 461, 365, 237, 493, 61, 317, 445, 125, 381]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 634, 637, 419, 0, 421, 608, 618, 0, 0, 878, 818, 414, 0, 425, 619, 613, 0, 0, 408, 421, 263,
  0, 249, 632, 621, 0, 0, 452, 421, 414, 437, 0, 0, 256, 269, 428, 0, 412, 431, 0, 426, 621, 612,
  0, 0, 420, 417, 412, 432, 0, 0, 268, 293, 0, 606, 622, 429, 0, 407, 244, 272, 0, 0, 412, 413,
  776, 0, 795, 653, 620, 0, 0, 618, 629, 414, 0, 422, 949, 964, 0, 0, 791, 853, 608, 0, 606, 793,
  817, 0, 0, 633, 631, 800, 0, 801, 421, 440, 0, 0, 625, 603, 413, 0, 411, 0, 608, 607, 421, 0,
  441, 434, 423, 0, 0, 624, 610, 787, 0, 809, 610, 626, 0, 435, 410, 0, 0, 623, 597, 423, 0, 406,
  246, 246, 0, 0, 661, 603, 784, 0, 791, 419, 421, 0, 0, 614, 632, 242, 0, 250, 403, 418, 0, 0,
  396, 453, 408, 0, 425, 599, 619, 0, 603, 595, 0, 0, 429, 417, 406, 423, 0, 0, 244, 253, 424, 0,
  432, 0, 413, 426, 417, 0, 421, 614, 628, 0, 0, 626, 630, 435, 0, 408, 428, 443, 0, 0, 630, 610,
  811, 0, 797, 641, 611, 0, 0, 246, 253, 413, 0, 427, 423, 424, 0, 0, 427, 421, 618, 0, 612, 0,
  422, 426, 241, 0, 279, 421, 415, 0, 0, 631, 608, 429, 0, 411, 0, 250, 250, 432, 0, 413, 246, 0,
  275, 418, 413, 0, 415, 413, 0, 0, 415, 427, 618, 0, 605, 409, 0, 418, 235, 259, 0, 0, 422, 430,
  594, 0, 627, 630, 0, 622, 822, 851, 0, 0, 420, 411, 605, 0, 616, 433, 0, 403, 446, 425, 0, 0,
  621, 621, 0, 618, 598, 427, 0, 416, 0, 409, 418, 254, 0, 265, 422, 414, 0]

theorem paths_eq : openPaths subDepth (top 192) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 192) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 7 10 11 12 15 16 20 24 25 29 31 36 39 42 43 47 49 55 56 59 64 66 68
  69 70 73 74 77 78 79 82 83 84 86 87 88 91 92 93 95 96 100 101 104 107 110
  112 116 117 119 120 121 124 128 131 136 137 138 140 141 145 146 150 154 156
  159 160 162 163 167 169 174 178 180 183 184 187 188 191 193 197 198 200 201
  202 207 210 214 216 218 221 225 229 230 233 237 242 246 250 252 254 257 262
  264 266 267 269 270 271 274 276 278 281 283 287 289 290 293 296 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 192) :=
  covered_of_runs_from hV (top_valid 192) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part192
