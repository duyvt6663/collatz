import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 49 of 290 (202 runs). -/

namespace Collatz.Floor43.Part049

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 352, 224, 480, 272, 144, 400, 176, 432, 112, 368, 240, 496, 152, 408, 88, 344, 216, 56,
  312, 209, 465, 49, 305, 113, 241, 497, 9, 265, 137, 393, 73, 329, 41, 297, 169, 185, 441, 121,
  377, 249, 19, 275, 339, 211, 467, 51, 307, 179, 435, 115, 371, 243, 499, 11, 267, 139, 395, 75,
  331, 203, 459, 43, 171, 427, 235, 491, 27, 283, 155, 411, 91, 347, 475, 59, 315, 187, 443, 123,
  379, 251, 507, 271, 143, 399, 207, 463, 47, 303, 175, 431, 111, 367, 239, 495, 31, 287, 351, 223,
  479]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 285, 258, 420, 0, 403, 435, 424, 0, 0, 418, 427, 595, 0, 609, 0, 418, 411, 398, 0, 411, 627,
  611, 0, 0, 603, 611, 415, 0, 411, 410, 428, 0, 0, 648, 615, 780, 0, 785, 600, 620, 0, 0, 429,
  436, 233, 0, 242, 419, 442, 0, 0, 637, 624, 404, 0, 443, 0, 257, 247, 452, 0, 431, 0, 421, 428,
  247, 0, 243, 415, 421, 0, 0, 273, 241, 0, 432, 438, 623, 629, 0, 0, 408, 422, 413, 0, 411, 610,
  622, 0, 0, 779, 796, 615, 0, 619, 605, 614, 0, 0, 411, 433, 0, 415, 421, 632, 0, 597, 422, 421,
  0, 0, 427, 436, 253, 0, 244, 447, 404, 0, 0, 606, 610, 427, 0, 412, 235, 252, 0, 0, 428, 412,
  413, 0, 421, 411, 425, 0, 0, 605, 601, 613, 0, 614, 781, 796, 0, 0, 437, 423, 648, 0, 618, 419,
  413, 0, 0, 263, 245, 600, 0, 627, 413, 416, 0, 0, 787, 776, 639, 0, 610, 635, 636, 0, 0, 421,
  409, 262, 0, 248, 432, 423, 0, 0, 447, 445, 639, 0, 596, 432, 444, 0, 628, 0, 597, 412, 432, 0,
  244, 246, 0, 0, 408, 414, 434, 0, 423, 623, 622, 0, 0, 800, 806, 603, 0, 629, 614, 594, 0, 0,
  470, 413, 425, 447, 0, 0, 635, 612, 772, 0, 819, 783, 821, 0, 0, 986, 972, 405, 0, 410, 645, 611,
  0, 0, 794, 794, 609, 0, 614, 426, 421, 0, 0, 396, 444, 620, 0, 602, 417, 0, 436, 238, 234, 0, 0,
  432, 420, 236, 0, 238, 599, 613, 0, 0, 415, 413, 436, 0, 427, 613, 635, 0, 0, 775, 792, 633, 0,
  638, 243, 244, 0, 0, 411, 429, 422, 0, 416, 409, 405, 0, 0, 627, 598]

theorem paths_eq : openPaths subDepth (top 49) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 49) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 17 20 22 25 26 29 31 35 36 38 39 40 44 48 52 53 56 60 64 68 73
  77 79 83 86 88 91 92 93 95 96 97 101 104 107 109 113 117 121 122 125 130
  132 135 139 140 141 143 144 145 148 150 152 154 159 161 163 166 167 168 170
  171 172 176 180 184 186 188 190 194 196 202 204 207 208 211 212 213 215 216
  217 221 223 227 228 230 231 232 235 236 237 240 241 244 245 246 248 250 254
  257 260 265 269 271 275 278 280 283 284 285 287 292 294 297 301 302 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 49) :=
  covered_of_runs_from hV (top_valid 49) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part049
