import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 190 of 290 (202 runs). -/

namespace Collatz.Floor43.Part190

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  68, 196, 452, 36, 292, 164, 420, 228, 484, 20, 276, 148, 84, 340, 12, 140, 396, 204, 460, 108,
  364, 10, 266, 138, 394, 74, 330, 202, 458, 42, 298, 170, 106, 362, 186, 442, 122, 378, 250, 134,
  390, 70, 326, 454, 38, 294, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 86, 342, 214, 470,
  54, 310, 182, 438, 374, 246, 502, 14, 270, 142, 398, 78, 334, 206, 462, 174, 430, 110, 366, 238,
  211, 467, 51, 307, 115, 243, 499, 11, 267, 139, 395, 75, 331, 43, 299, 171, 187, 443, 123, 379,
  251]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 412, 451, 646, 629, 0, 0, 407, 416, 805, 0, 794, 640, 627, 0, 0, 609, 616, 415, 0, 413, 436,
  0, 416, 612, 613, 0, 0, 404, 414, 608, 0, 628, 413, 419, 0, 424, 0, 418, 248, 255, 0, 412, 0,
  430, 0, 602, 610, 417, 0, 426, 256, 0, 232, 405, 440, 0, 422, 0, 434, 248, 244, 0, 422, 411, 0,
  0, 612, 619, 818, 0, 818, 613, 614, 0, 0, 607, 621, 407, 0, 415, 252, 244, 0, 0, 420, 429, 409,
  0, 438, 624, 617, 0, 0, 414, 439, 426, 438, 0, 0, 246, 263, 411, 0, 438, 236, 242, 0, 0, 429,
  433, 632, 0, 615, 426, 421, 0, 0, 246, 265, 425, 0, 422, 627, 607, 0, 0, 452, 457, 419, 459, 0,
  0, 627, 607, 417, 0, 425, 615, 611, 0, 0, 785, 811, 416, 0, 418, 607, 612, 0, 0, 416, 407, 254,
  0, 249, 415, 421, 0, 0, 609, 627, 822, 0, 798, 635, 611, 0, 0, 803, 795, 1009, 0, 979, 802, 806,
  0, 0, 595, 627, 780, 0, 774, 612, 605, 0, 0, 642, 627, 407, 0, 414, 0, 435, 443, 427, 0, 439,
  613, 622, 0, 0, 426, 420, 245, 0, 256, 615, 606, 0, 0, 424, 410, 427, 0, 416, 602, 601, 0, 0,
  772, 852, 603, 0, 612, 410, 0, 434, 243, 261, 0, 0, 416, 435, 608, 0, 610, 449, 411, 0, 407, 434,
  0, 0, 250, 252, 414, 0, 409, 252, 260, 0, 436, 413, 0, 622, 0, 623, 422, 431, 0, 0, 409, 411,
  622, 0, 608, 810, 788, 0, 0, 612, 635, 602, 0, 608, 438, 435, 0, 422, 424, 0, 0, 610, 609, 412,
  0, 413, 439, 408, 0, 0, 244, 267, 410, 0, 417, 608, 619, 0, 0, 427, 423]

theorem paths_eq : openPaths subDepth (top 190) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 190) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 9 11 12 13 16 17 20 23 25 29 32 34 38 42 46 47 50 54 57 61 67 68
  69 71 72 73 76 77 80 85 87 90 91 95 97 102 106 111 113 115 120 123 124 128
  130 134 137 139 142 143 144 147 148 152 156 160 161 162 164 165 166 169 170
  171 173 174 175 178 179 180 182 183 184 187 188 191 194 197 199 203 207 208
  212 215 217 220 221 222 224 227 232 234 236 238 241 246 250 255 257 259 263
  266 267 268 271 272 273 275 277 280 284 287 289 294 297 298 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 190) :=
  covered_of_runs_from hV (top_valid 190) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part190
