import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 156 of 290 (202 runs). -/

namespace Collatz.Floor43.Part156

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 400, 80, 336, 208, 464, 48, 304, 368, 240, 496, 8, 264, 72, 200, 456, 40, 296, 168,
  424, 104, 360, 232, 488, 24, 280, 152, 408, 88, 344, 216, 472, 56, 312, 184, 440, 120, 376, 504,
  12, 268, 140, 396, 76, 332, 204, 460, 300, 172, 428, 236, 492, 60, 316, 380, 252, 508, 70, 326,
  198, 38, 294, 166, 422, 102, 358, 278, 150, 406, 214, 470, 14, 270, 142, 78, 334, 238, 494, 85,
  341, 181, 437, 117, 373, 245, 13, 269, 141, 397, 205, 461, 301, 173, 429, 61, 317, 381, 253, 509]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  434, 0, 454, 603, 629, 0, 0, 408, 415, 253, 0, 243, 600, 616, 0, 0, 800, 786, 416, 0, 439, 613,
  633, 0, 0, 237, 239, 417, 0, 442, 407, 421, 0, 0, 426, 434, 617, 0, 602, 412, 433, 0, 0, 240,
  247, 0, 410, 429, 602, 600, 0, 0, 444, 410, 792, 0, 781, 607, 604, 0, 0, 625, 617, 424, 0, 416,
  242, 253, 0, 0, 429, 432, 415, 0, 433, 606, 609, 0, 0, 614, 663, 796, 0, 785, 439, 408, 0, 0,
  618, 669, 633, 0, 619, 789, 791, 0, 0, 813, 798, 997, 0, 964, 420, 440, 0, 0, 643, 631, 832, 0,
  782, 605, 602, 0, 0, 617, 620, 454, 0, 439, 0, 437, 412, 0, 633, 609, 807, 0, 787, 421, 411, 0,
  0, 624, 610, 450, 0, 405, 250, 246, 0, 0, 632, 641, 419, 0, 405, 0, 410, 421, 422, 0, 413, 614,
  599, 0, 436, 416, 0, 0, 247, 239, 0, 259, 238, 434, 0, 423, 429, 411, 0, 0, 408, 429, 642, 0,
  619, 427, 0, 418, 647, 627, 0, 0, 425, 421, 420, 427, 0, 0, 653, 601, 871, 0, 811, 626, 606, 0,
  0, 611, 614, 420, 0, 419, 416, 407, 0, 0, 423, 432, 621, 0, 605, 416, 0, 426, 256, 253, 0, 415,
  423, 0, 0, 628, 605, 422, 0, 417, 0, 433, 434, 253, 0, 247, 432, 0, 409, 260, 246, 0, 238, 0,
  236, 428, 426, 0, 432, 0, 399, 267, 252, 0, 0, 425, 409, 610, 0, 610, 427, 420, 0, 612, 0, 635,
  773, 822, 0, 0, 434, 409, 638, 0, 618, 604, 0, 627, 422, 430, 0, 414, 0, 426, 413, 431, 0, 0,
  616, 619, 255, 0, 260, 456, 419, 0, 0, 402, 431, 421, 0, 415, 643, 593, 0]

theorem paths_eq : openPaths subDepth (top 156) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 156) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 12 13 16 17 18 21 22 27 30 34 36 38 40 46 48 49 53 54 56 57 58 61
  62 65 70 72 75 76 79 80 81 83 84 88 89 90 92 93 94 97 98 99 101 102 106
  107 108 110 111 112 115 116 119 122 125 126 128 129 133 134 137 142 143 146
  149 152 154 157 163 167 169 173 176 179 181 185 187 191 192 194 195 196 199
  200 203 205 209 212 215 219 223 224 227 230 234 238 244 248 253 255 257 259
  263 264 265 268 270 272 273 275 277 281 283 287 291 295 297 300 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 156) :=
  covered_of_runs_from hV (top_valid 156) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part156
