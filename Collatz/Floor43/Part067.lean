import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 67 of 290 (202 runs). -/

namespace Collatz.Floor43.Part067

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 132, 388, 196, 452, 36, 164, 420, 52, 308, 116, 244, 500, 76, 332, 172, 428, 108, 364,
  492, 10, 266, 138, 74, 330, 42, 298, 170, 426, 106, 362, 234, 490, 154, 410, 90, 346, 218, 6,
  262, 134, 390, 70, 326, 198, 454, 38, 294, 422, 102, 358, 22, 278, 150, 406, 342, 214, 470, 54,
  310, 182, 438, 118, 374, 246, 502, 142, 398, 78, 334, 206, 46, 302, 174, 430, 110, 366, 238, 494,
  19, 275, 83, 211, 467, 179, 435, 11, 267, 139, 43, 299, 107, 363, 235, 491, 155, 411, 91, 347,
  219]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  772, 782, 0, 0, 619, 597, 610, 0, 593, 414, 409, 0, 425, 445, 0, 0, 602, 626, 427, 0, 415, 0,
  619, 637, 428, 0, 410, 411, 426, 0, 0, 244, 248, 0, 441, 422, 605, 633, 0, 0, 424, 409, 414, 435,
  0, 0, 261, 255, 252, 249, 0, 0, 409, 410, 632, 0, 614, 426, 420, 0, 453, 0, 424, 438, 427, 0, 0,
  651, 623, 411, 0, 411, 0, 418, 416, 247, 0, 250, 614, 0, 633, 412, 425, 0, 0, 244, 271, 405, 0,
  438, 837, 779, 0, 0, 640, 623, 604, 0, 665, 426, 413, 0, 419, 409, 0, 0, 249, 257, 419, 0, 417,
  630, 611, 0, 0, 414, 433, 619, 0, 616, 416, 409, 0, 0, 625, 599, 778, 0, 791, 407, 406, 0, 0,
  593, 633, 425, 0, 414, 273, 247, 0, 0, 630, 611, 435, 0, 406, 0, 426, 422, 251, 0, 256, 413, 412,
  0, 805, 789, 0, 0, 622, 610, 621, 0, 641, 408, 413, 0, 430, 0, 426, 417, 426, 0, 0, 659, 607,
  792, 0, 787, 958, 979, 0, 0, 784, 794, 633, 0, 655, 787, 812, 0, 0, 629, 622, 615, 0, 634, 450,
  410, 0, 429, 410, 0, 0, 244, 254, 429, 0, 408, 637, 609, 0, 0, 428, 415, 412, 416, 0, 0, 627,
  615, 789, 0, 799, 606, 606, 0, 0, 621, 621, 450, 0, 437, 238, 255, 0, 0, 439, 416, 438, 431, 0,
  0, 257, 246, 0, 418, 414, 623, 628, 0, 0, 422, 427, 0, 420, 427, 265, 0, 260, 0, 406, 422, 613,
  0, 619, 409, 416, 0, 602, 623, 0, 0, 405, 418, 0, 817, 792, 627, 0, 610, 619, 613, 0, 0, 424,
  441, 0, 425, 426, 281, 0, 240, 422, 416, 0, 0, 599, 619, 408, 0, 432]

theorem paths_eq : openPaths subDepth (top 67) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 67) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 8 10 13 17 20 23 26 28 34 36 37 41 43 48 53 56 58 62 64 68 71
  74 78 80 82 87 90 91 94 95 96 98 100 103 108 111 112 116 119 121 125 126
  128 129 133 134 137 142 143 146 149 153 156 157 160 161 162 164 166 170 172
  176 177 179 180 181 184 185 186 188 189 190 193 194 195 197 199 202 207 210
  211 215 217 221 222 224 225 226 229 230 233 238 240 245 249 250 254 257 262
  264 266 268 271 275 277 278 279 281 282 283 287 290 294 298 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 67) :=
  covered_of_runs_from hV (top_valid 67) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part067
