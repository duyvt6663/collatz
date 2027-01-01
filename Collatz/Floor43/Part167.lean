import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 167 of 290 (202 runs). -/

namespace Collatz.Floor43.Part167

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 132, 388, 196, 452, 100, 356, 12, 268, 140, 76, 332, 28, 284, 156, 412, 220, 476, 60, 188,
  444, 37, 165, 421, 229, 485, 85, 341, 469, 53, 309, 181, 437, 117, 373, 29, 285, 413, 93, 349,
  253, 509, 11, 267, 139, 75, 331, 27, 283, 155, 411, 91, 347, 219, 475, 59, 187, 443, 251, 507,
  263, 135, 391, 71, 327, 199, 455, 39, 295, 167, 423, 103, 359, 231, 487, 23, 279, 343, 215, 471,
  55, 311, 183, 439, 119, 375, 247, 503, 31, 287, 159, 415, 95, 351, 223, 479, 63, 319, 127, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  427, 0, 422, 0, 616, 610, 420, 0, 430, 259, 0, 247, 410, 415, 0, 410, 0, 423, 243, 242, 0, 0,
  415, 437, 612, 0, 605, 452, 408, 0, 434, 0, 428, 249, 254, 0, 787, 0, 794, 629, 637, 0, 0, 630,
  629, 436, 0, 415, 400, 0, 409, 652, 616, 0, 0, 416, 403, 618, 638, 0, 0, 443, 410, 415, 0, 416,
  0, 608, 607, 423, 0, 439, 254, 0, 251, 427, 415, 0, 627, 0, 616, 417, 436, 0, 411, 0, 409, 599,
  619, 0, 0, 425, 419, 620, 0, 605, 800, 807, 0, 0, 403, 437, 609, 0, 600, 621, 631, 0, 0, 425,
  399, 431, 421, 0, 0, 254, 248, 445, 0, 436, 249, 0, 243, 427, 404, 0, 424, 415, 0, 0, 617, 630,
  414, 0, 437, 0, 432, 413, 250, 0, 233, 0, 788, 775, 602, 0, 645, 616, 634, 0, 0, 411, 431, 246,
  0, 253, 430, 446, 0, 0, 420, 404, 592, 0, 634, 414, 423, 0, 643, 0, 610, 409, 415, 0, 296, 246,
  0, 0, 406, 407, 406, 422, 0, 0, 412, 411, 628, 0, 606, 622, 607, 0, 0, 423, 429, 609, 0, 595,
  790, 815, 0, 0, 783, 793, 641, 0, 600, 612, 599, 0, 0, 429, 431, 771, 0, 790, 611, 617, 0, 0,
  960, 969, 781, 0, 779, 270, 237, 0, 0, 407, 425, 416, 0, 410, 423, 415, 0, 0, 594, 599, 613, 0,
  597, 776, 809, 0, 0, 421, 414, 608, 0, 626, 441, 450, 0, 0, 237, 250, 604, 0, 623, 407, 438, 0,
  607, 0, 621, 411, 406, 0, 0, 248, 258, 415, 0, 417, 796, 819, 0, 0, 609, 622, 633, 0, 619, 416,
  405, 0, 0, 438, 414, 269, 0, 242, 426, 0, 421, 0, 621, 616, 470, 0, 421]

theorem paths_eq : openPaths subDepth (top 167) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 167) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 8 12 15 19 24 26 28 32 36 38 39 40 43 44 47 50 52 56 58 62 65 68 71
  75 78 80 82 86 88 92 95 96 97 100 102 104 105 106 110 112 117 122 126 130
  131 134 137 142 143 144 146 147 148 152 156 160 162 164 166 170 172 178 180
  184 186 188 189 190 194 197 198 199 202 203 204 206 207 208 212 213 215 216
  217 220 221 222 224 226 231 234 238 239 240 242 243 244 247 249 251 253 258
  260 262 266 268 273 276 277 280 281 282 284 286 290 294 298 299 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 167) :=
  covered_of_runs_from hV (top_valid 167) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part167
