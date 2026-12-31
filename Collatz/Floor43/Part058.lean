import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 58 of 290 (202 runs). -/

namespace Collatz.Floor43.Part058

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  162, 418, 98, 354, 482, 18, 274, 402, 50, 306, 114, 370, 242, 498, 26, 282, 346, 218, 474, 186,
  442, 161, 417, 97, 353, 481, 17, 273, 401, 81, 337, 49, 305, 177, 433, 113, 369, 241, 497, 149,
  405, 85, 341, 469, 53, 309, 181, 437, 117, 373, 245, 501, 13, 269, 141, 397, 77, 333, 205, 461,
  45, 301, 173, 109, 365, 29, 285, 157, 413, 93, 221, 477, 61, 317, 189, 445, 125, 381, 253, 509,
  83, 339, 179, 435, 115, 371, 243, 11, 267, 139, 395, 203, 459, 299, 171, 427, 59, 315, 379, 251,
  507]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  258, 0, 241, 424, 429, 0, 0, 593, 603, 452, 0, 438, 0, 405, 451, 610, 0, 626, 408, 403, 0, 409,
  0, 414, 0, 413, 415, 632, 0, 597, 637, 0, 612, 781, 779, 0, 0, 424, 436, 621, 0, 635, 0, 252,
  279, 401, 0, 413, 433, 421, 0, 0, 425, 446, 618, 0, 612, 242, 0, 259, 434, 412, 0, 0, 234, 245,
  421, 0, 430, 623, 611, 0, 0, 452, 424, 414, 408, 0, 0, 627, 616, 412, 0, 419, 0, 419, 430, 242,
  0, 253, 419, 423, 0, 430, 428, 0, 0, 618, 635, 406, 0, 406, 269, 251, 0, 0, 624, 633, 827, 0,
  809, 419, 436, 0, 0, 631, 606, 0, 249, 248, 433, 0, 409, 604, 648, 0, 0, 424, 428, 429, 411, 0,
  0, 616, 645, 418, 0, 445, 638, 600, 0, 0, 767, 765, 423, 0, 437, 613, 601, 0, 0, 443, 415, 261,
  0, 238, 431, 409, 0, 0, 652, 595, 780, 0, 810, 619, 654, 0, 0, 624, 644, 411, 0, 408, 254, 247,
  0, 0, 419, 433, 451, 0, 412, 642, 619, 0, 0, 410, 419, 437, 416, 0, 0, 238, 249, 0, 600, 609,
  803, 0, 785, 417, 412, 0, 0, 623, 615, 412, 0, 425, 0, 601, 612, 419, 0, 408, 972, 970, 0, 0,
  775, 794, 620, 0, 612, 793, 780, 0, 0, 605, 605, 789, 0, 800, 408, 427, 0, 0, 602, 627, 0, 239,
  252, 432, 0, 431, 0, 411, 404, 248, 0, 242, 435, 402, 0, 0, 603, 614, 421, 0, 402, 0, 649, 638,
  826, 0, 780, 415, 421, 0, 0, 606, 634, 0, 610, 636, 415, 0, 411, 0, 431, 414, 431, 0, 426, 621,
  632, 0, 0, 249, 263, 419, 0, 425, 406, 436, 0, 0, 417, 408, 610, 0, 611]

theorem paths_eq : openPaths subDepth (top 58) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 58) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 14 17 19 23 26 29 30 32 33 34 37 39 41 44 48 52 54 56 60 65 69 70
  74 76 80 83 86 90 93 97 98 101 106 107 108 110 111 115 116 120 123 124 128
  130 134 137 139 142 143 144 147 148 152 156 160 161 162 164 165 166 169 170
  173 178 180 183 184 188 190 196 197 198 200 201 205 206 209 212 215 216 217
  220 221 222 224 225 226 229 230 231 233 234 238 239 243 247 251 256 257 260
  263 264 266 267 271 272 274 275 278 281 284 286 291 294 298 300 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 58) :=
  covered_of_runs_from hV (top_valid 58) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part058
