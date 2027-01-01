import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 144 of 290 (202 runs). -/

namespace Collatz.Floor43.Part144

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  130, 386, 66, 322, 450, 18, 274, 82, 338, 210, 466, 370, 242, 498, 154, 410, 314, 186, 442, 250,
  506, 129, 385, 65, 321, 449, 17, 273, 145, 401, 81, 337, 209, 465, 49, 305, 369, 241, 497, 21,
  277, 149, 405, 85, 341, 213, 469, 53, 309, 437, 117, 373, 13, 269, 141, 77, 333, 45, 301, 173,
  429, 109, 365, 237, 493, 29, 285, 157, 413, 93, 349, 221, 477, 61, 189, 445, 125, 381, 253, 509,
  147, 403, 83, 339, 211, 51, 307, 267, 139, 395, 171, 427, 107, 363, 235, 491, 27, 283, 347, 219,
  475]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 261, 256, 423, 0, 423, 609, 624, 0, 0, 427, 427, 421, 411, 0, 415, 448, 0, 0, 612, 634, 0,
  606, 616, 786, 0, 785, 416, 411, 0, 0, 642, 634, 0, 447, 425, 432, 0, 414, 611, 617, 0, 0, 249,
  248, 411, 0, 430, 408, 0, 426, 443, 454, 0, 0, 641, 625, 0, 433, 405, 260, 0, 272, 248, 257, 0,
  0, 399, 414, 622, 0, 627, 427, 413, 0, 416, 0, 424, 408, 0, 413, 646, 592, 0, 0, 417, 415, 270,
  0, 254, 615, 607, 0, 0, 790, 803, 426, 0, 428, 602, 613, 0, 0, 236, 256, 411, 0, 427, 433, 414,
  0, 0, 405, 430, 635, 0, 605, 626, 614, 0, 0, 421, 418, 650, 0, 620, 806, 796, 0, 0, 431, 422,
  608, 0, 611, 424, 410, 0, 0, 246, 231, 620, 0, 615, 436, 421, 0, 444, 0, 427, 252, 253, 0, 0,
  436, 418, 0, 423, 409, 609, 0, 604, 407, 425, 0, 406, 0, 423, 250, 243, 0, 643, 601, 0, 0, 428,
  408, 255, 0, 243, 412, 412, 0, 0, 820, 809, 625, 0, 604, 609, 618, 0, 0, 411, 442, 981, 0, 980,
  801, 782, 0, 0, 612, 612, 810, 0, 788, 652, 608, 0, 0, 804, 787, 430, 0, 421, 617, 656, 0, 0,
  448, 416, 643, 615, 0, 0, 409, 424, 411, 0, 414, 632, 617, 0, 0, 786, 789, 649, 0, 613, 413, 442,
  0, 0, 244, 248, 414, 0, 424, 617, 600, 0, 0, 435, 411, 246, 247, 0, 0, 411, 436, 403, 431, 0, 0,
  407, 406, 625, 0, 599, 597, 612, 0, 0, 424, 423, 430, 0, 433, 622, 608, 0, 0, 810, 795, 608, 0,
  599, 263, 257, 0, 0, 424, 405, 439, 0, 427, 429, 403, 0, 0, 613, 598]

theorem paths_eq : openPaths subDepth (top 144) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 144) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 13 16 20 22 23 24 26 27 31 32 35 38 40 45 48 51 55 56 59 63 68 71
  73 77 80 82 86 90 91 94 95 96 99 100 105 108 112 114 116 117 118 122 125
  126 127 130 132 134 136 141 143 145 149 154 157 159 161 163 167 171 172 176
  180 184 185 186 188 189 190 194 195 197 198 199 202 203 204 206 207 208 211
  212 213 216 217 221 223 227 230 232 235 236 237 239 241 246 249 250 254 259
  261 265 267 269 270 271 275 278 280 283 284 285 287 292 294 297 301 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 144) :=
  covered_of_runs_from hV (top_valid 144) paths_eq (by decide) (by decide)
    (fun i hi => a122 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part144
