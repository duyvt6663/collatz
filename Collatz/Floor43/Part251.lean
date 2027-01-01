import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 251 of 290 (202 runs). -/

namespace Collatz.Floor43.Part251

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  36, 292, 420, 100, 356, 340, 212, 468, 52, 308, 180, 436, 244, 500, 284, 156, 412, 220, 476, 124,
  380, 21, 277, 53, 309, 181, 117, 373, 141, 397, 77, 333, 205, 461, 109, 365, 237, 317, 189, 445,
  253, 509, 35, 291, 419, 99, 355, 19, 275, 339, 211, 467, 51, 307, 179, 435, 115, 371, 243, 499,
  23, 279, 407, 87, 343, 55, 311, 183, 439, 119, 375, 247, 503, 15, 271, 143, 399, 79, 335, 207,
  463, 47, 303, 111, 239, 495, 31, 159, 415, 95, 351, 223, 479, 63, 319, 191, 447, 127, 383, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  641, 630, 0, 0, 413, 416, 428, 414, 0, 0, 243, 243, 427, 0, 418, 0, 409, 414, 424, 0, 407, 651,
  640, 0, 0, 664, 622, 768, 0, 777, 420, 414, 0, 0, 605, 605, 0, 604, 619, 432, 0, 419, 432, 0,
  417, 422, 418, 0, 0, 648, 621, 0, 428, 421, 242, 0, 265, 0, 264, 232, 419, 0, 443, 250, 236, 0,
  0, 406, 415, 417, 0, 414, 631, 608, 0, 0, 431, 438, 401, 410, 0, 0, 242, 256, 614, 613, 0, 0,
  429, 407, 410, 0, 442, 628, 632, 0, 0, 811, 797, 623, 0, 618, 0, 417, 416, 634, 0, 629, 416, 413,
  0, 415, 0, 422, 415, 415, 0, 0, 636, 610, 0, 428, 424, 253, 0, 267, 616, 0, 613, 409, 411, 0,
  434, 0, 412, 241, 246, 0, 0, 458, 408, 0, 246, 259, 429, 0, 433, 439, 416, 0, 0, 427, 421, 624,
  0, 647, 631, 625, 0, 0, 774, 769, 416, 0, 403, 616, 638, 0, 0, 420, 440, 240, 0, 250, 605, 621,
  0, 0, 413, 418, 620, 0, 614, 446, 416, 0, 420, 0, 413, 240, 261, 0, 0, 431, 437, 0, 403, 425,
  618, 0, 614, 418, 440, 0, 0, 246, 249, 668, 0, 615, 786, 825, 0, 0, 410, 422, 624, 0, 623, 610,
  611, 0, 0, 435, 431, 254, 0, 247, 418, 450, 0, 0, 833, 808, 626, 0, 612, 607, 619, 0, 0, 434,
  418, 429, 0, 426, 255, 255, 0, 444, 423, 0, 622, 0, 629, 411, 427, 0, 0, 427, 400, 610, 614, 0,
  0, 432, 408, 421, 0, 433, 594, 608, 0, 0, 799, 785, 598, 0, 606, 609, 596, 0, 0, 782, 798, 427,
  0, 420, 625, 633, 0, 0, 648, 607, 807, 0, 776, 790, 790, 0, 0, 974, 976]

theorem paths_eq : openPaths subDepth (top 251) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 251) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 5 7 12 16 18 21 22 25 26 27 29 30 34 35 37 38 41 44 46 50 53 58 62 67
  69 72 73 77 79 84 85 89 92 94 97 98 99 101 104 107 109 113 115 119 122 126
  128 130 134 139 143 147 151 153 155 156 157 160 161 162 165 166 170 174 175
  179 182 184 188 193 196 198 200 202 207 209 210 211 214 216 218 219 220 224
  228 232 233 234 236 237 238 242 245 249 252 254 256 260 262 266 269 271 274
  275 276 278 279 280 283 284 285 288 289 292 293 294 296 297 298 301 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 251) :=
  covered_of_runs_from hV (top_valid 251) paths_eq (by decide) (by decide)
    (fun i hi => a123 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part251
