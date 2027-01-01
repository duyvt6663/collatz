import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 259 of 290 (202 runs). -/

namespace Collatz.Floor43.Part259

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 96, 224, 480, 16, 144, 400, 176, 432, 112, 368, 240, 496, 152, 408, 88, 344, 472, 56,
  312, 2, 258, 130, 386, 322, 194, 450, 34, 290, 162, 418, 98, 354, 226, 482, 18, 274, 402, 82,
  338, 50, 306, 178, 434, 114, 370, 242, 498, 26, 282, 154, 410, 90, 346, 218, 474, 58, 314, 186,
  122, 378, 134, 390, 70, 326, 198, 22, 278, 150, 406, 86, 342, 214, 470, 54, 310, 118, 246, 502,
  135, 391, 71, 327, 199, 23, 279, 87, 343, 215, 471, 119, 247, 503, 159, 415, 63, 191, 447, 255,
  511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 465, 432, 236, 0, 247, 427, 0, 416, 0, 620, 621, 408, 0, 414, 418, 429, 0, 620, 0, 630, 439,
  409, 0, 0, 428, 426, 616, 0, 626, 625, 647, 0, 0, 405, 421, 610, 0, 636, 809, 781, 0, 0, 245,
  250, 418, 0, 421, 655, 624, 0, 0, 409, 415, 416, 433, 0, 0, 428, 421, 237, 0, 236, 0, 788, 782,
  612, 0, 609, 609, 622, 0, 0, 396, 429, 424, 421, 0, 0, 426, 408, 600, 0, 632, 765, 804, 0, 0,
  998, 971, 781, 0, 806, 623, 609, 0, 0, 785, 775, 611, 0, 646, 641, 640, 0, 0, 421, 441, 587, 0,
  615, 415, 424, 0, 421, 0, 424, 254, 256, 0, 0, 422, 416, 0, 416, 424, 614, 0, 628, 407, 413, 0,
  0, 255, 251, 597, 0, 619, 780, 777, 0, 0, 460, 416, 612, 0, 645, 0, 414, 420, 588, 0, 597, 780,
  801, 0, 0, 598, 620, 602, 0, 622, 419, 435, 0, 0, 242, 259, 415, 0, 442, 427, 410, 0, 0, 615,
  610, 424, 0, 430, 0, 401, 419, 267, 0, 247, 0, 445, 437, 249, 0, 258, 423, 430, 0, 0, 656, 625,
  421, 0, 409, 640, 609, 0, 0, 424, 423, 248, 0, 236, 412, 417, 0, 0, 783, 788, 620, 0, 621, 624,
  616, 0, 0, 430, 418, 428, 0, 414, 252, 255, 0, 425, 415, 0, 633, 0, 624, 397, 432, 0, 428, 0,
  408, 248, 242, 0, 0, 437, 428, 597, 0, 610, 433, 425, 0, 0, 596, 608, 427, 0, 418, 797, 0, 777,
  635, 635, 0, 0, 623, 675, 454, 0, 435, 0, 430, 422, 620, 633, 0, 0, 416, 443, 424, 0, 419, 243,
  262, 0, 463, 0, 422, 0, 603, 639, 405, 0, 424, 238, 0, 260, 436, 407, 0]

theorem paths_eq : openPaths subDepth (top 259) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 259) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 11 14 16 20 22 26 29 30 31 35 38 39 40 44 48 49 53 55 59 64 65 66
  68 69 70 74 76 80 83 84 85 88 89 90 92 93 94 97 98 99 101 102 103 107 110
  112 116 121 124 126 128 130 135 137 138 139 142 144 146 149 152 153 154 157
  158 159 161 163 168 171 175 176 179 182 187 191 196 197 200 202 206 210 214
  215 216 218 219 220 224 227 231 234 236 238 242 247 249 251 253 257 260 261
  263 264 265 268 269 272 275 277 281 284 288 292 293 296 300 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 259) :=
  covered_of_runs_from hV (top_valid 259) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part259
