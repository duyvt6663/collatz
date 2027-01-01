import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 52 of 290 (202 runs). -/

namespace Collatz.Floor43.Part052

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  18, 274, 146, 82, 338, 242, 498, 74, 330, 202, 42, 298, 170, 426, 106, 362, 282, 154, 410, 218,
  474, 137, 393, 73, 329, 201, 41, 297, 169, 425, 105, 361, 233, 489, 281, 153, 409, 217, 473, 5,
  261, 133, 389, 69, 325, 197, 453, 165, 421, 101, 357, 485, 21, 277, 405, 85, 341, 213, 469, 53,
  309, 181, 437, 117, 373, 245, 501, 269, 141, 397, 205, 461, 45, 301, 173, 429, 109, 365, 237,
  493, 3, 259, 67, 323, 195, 451, 99, 227, 483, 51, 307, 179, 115, 371, 139, 395, 43, 171, 427,
  235, 491]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 419, 414, 636, 0, 609, 426, 419, 0, 418, 0, 419, 240, 248, 0, 420, 410, 0, 0, 261, 274, 402,
  412, 0, 0, 619, 636, 408, 0, 455, 0, 408, 407, 609, 0, 610, 771, 827, 0, 0, 635, 611, 612, 0,
  604, 420, 417, 0, 0, 425, 446, 418, 0, 439, 613, 683, 0, 428, 406, 0, 0, 250, 236, 419, 407, 0,
  0, 244, 249, 407, 0, 420, 605, 650, 0, 0, 414, 424, 413, 450, 0, 0, 604, 618, 793, 0, 767, 623,
  636, 0, 0, 614, 635, 435, 0, 443, 301, 234, 0, 0, 423, 398, 404, 405, 0, 0, 418, 449, 609, 0,
  610, 417, 0, 430, 238, 238, 0, 251, 241, 0, 0, 416, 421, 438, 0, 423, 619, 625, 0, 0, 618, 610,
  429, 0, 426, 637, 620, 0, 0, 772, 788, 0, 250, 243, 434, 0, 405, 614, 615, 0, 0, 418, 415, 435,
  442, 0, 0, 609, 638, 424, 0, 419, 0, 410, 412, 783, 0, 775, 620, 611, 0, 0, 623, 644, 441, 0,
  405, 431, 436, 0, 0, 608, 628, 768, 0, 783, 654, 629, 0, 0, 788, 794, 989, 0, 991, 780, 786, 0,
  0, 631, 624, 410, 412, 0, 0, 414, 434, 631, 0, 627, 427, 0, 418, 254, 241, 0, 0, 420, 410, 251,
  0, 261, 628, 656, 0, 0, 410, 440, 471, 0, 422, 622, 604, 0, 0, 816, 802, 642, 0, 608, 0, 609,
  651, 416, 0, 417, 798, 0, 795, 627, 628, 0, 0, 625, 617, 433, 0, 412, 0, 411, 421, 634, 622, 0,
  0, 417, 425, 0, 429, 414, 611, 0, 621, 416, 406, 0, 408, 0, 433, 260, 260, 0, 424, 0, 422, 260,
  248, 0, 469, 0, 439, 0, 600, 611, 418, 0, 415, 270, 0, 240, 442, 419, 0]

theorem paths_eq : openPaths subDepth (top 52) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 52) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 11 15 20 25 26 29 32 35 36 37 40 41 42 44 46 50 53 55 58 63 68 72
  73 77 79 83 84 86 87 88 91 92 95 100 102 106 108 110 113 118 123 126 127
  130 131 134 136 139 140 143 147 148 152 154 158 161 164 165 167 168 169 172
  173 176 178 182 183 185 186 187 190 191 192 194 195 196 199 200 202 206 209
  212 217 221 223 227 230 232 235 236 237 239 241 242 245 246 248 249 250 253
  254 257 260 262 266 269 272 274 278 282 286 292 293 296 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 52) :=
  covered_of_runs_from hV (top_valid 52) paths_eq (by decide) (by decide)
    (fun i hi => a119 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part052
