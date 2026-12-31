import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 180 of 290 (202 runs). -/

namespace Collatz.Floor43.Part180

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 130, 386, 194, 450, 18, 274, 146, 402, 82, 338, 50, 306, 434, 218, 474, 58, 314, 378, 250,
  506, 1, 129, 385, 193, 449, 17, 273, 145, 401, 81, 337, 209, 465, 49, 305, 433, 113, 369, 21,
  277, 149, 405, 85, 341, 213, 469, 181, 437, 117, 373, 501, 141, 397, 77, 333, 205, 45, 301, 173,
  429, 109, 365, 237, 493, 29, 285, 157, 413, 93, 349, 221, 477, 61, 317, 189, 445, 125, 253, 509,
  275, 147, 403, 211, 467, 115, 371, 331, 203, 459, 43, 299, 171, 427, 235, 491, 27, 283, 411, 91,
  347]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 433, 405, 639, 621, 0, 0, 433, 442, 0, 242, 236, 416, 0, 425, 626, 0, 618, 417, 415, 0, 0,
  643, 612, 794, 0, 794, 439, 418, 0, 0, 617, 617, 0, 630, 616, 421, 0, 406, 0, 417, 440, 0, 268,
  256, 411, 0, 421, 238, 239, 0, 0, 419, 419, 432, 0, 426, 408, 425, 0, 0, 644, 624, 435, 434, 0,
  593, 0, 632, 450, 420, 0, 234, 279, 0, 0, 427, 418, 0, 614, 636, 419, 0, 403, 620, 662, 0, 0,
  764, 813, 410, 0, 422, 613, 646, 0, 0, 417, 418, 235, 0, 251, 635, 593, 0, 0, 414, 405, 414, 415,
  0, 0, 247, 242, 416, 0, 434, 245, 0, 245, 402, 408, 0, 0, 410, 440, 608, 0, 633, 617, 621, 0, 0,
  436, 404, 645, 0, 603, 776, 796, 0, 256, 254, 0, 0, 412, 465, 610, 0, 612, 424, 448, 0, 418, 0,
  412, 406, 0, 411, 250, 251, 0, 0, 460, 447, 620, 0, 653, 416, 411, 0, 423, 0, 420, 627, 619, 0,
  0, 783, 791, 608, 0, 612, 594, 638, 0, 0, 440, 419, 254, 0, 270, 415, 432, 0, 0, 627, 635, 412,
  0, 416, 615, 598, 0, 0, 799, 819, 972, 0, 987, 792, 783, 0, 0, 636, 605, 815, 0, 801, 629, 616,
  0, 0, 811, 797, 422, 0, 405, 616, 695, 0, 0, 430, 417, 622, 618, 0, 0, 420, 412, 0, 424, 421,
  410, 0, 443, 611, 637, 0, 423, 423, 0, 0, 248, 245, 248, 260, 0, 0, 433, 437, 399, 415, 0, 0,
  409, 419, 629, 0, 618, 699, 592, 0, 0, 814, 786, 417, 0, 417, 626, 624, 0, 619, 606, 0, 0, 414,
  413, 620, 0, 621, 419, 417, 0, 416, 0, 414, 247, 251, 0, 0, 403, 430]

theorem paths_eq : openPaths subDepth (top 180) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 180) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 8 12 15 17 19 23 24 26 27 31 32 34 35 38 41 45 49 54 57 61 62 64 68
  70 76 79 80 83 85 88 89 90 93 94 98 102 103 107 109 114 119 124 126 128 129
  130 134 137 138 139 142 147 149 151 155 158 163 165 167 169 173 175 178 179
  180 182 183 184 188 192 196 197 200 202 205 206 207 209 210 211 214 215 216
  218 219 220 223 224 225 228 229 233 235 239 242 245 247 250 255 260 262 266
  269 270 271 274 275 276 279 280 282 283 287 290 292 296 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 180) :=
  covered_of_runs_from hV (top_valid 180) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part180
