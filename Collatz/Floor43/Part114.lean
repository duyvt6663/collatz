import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 114 of 290 (202 runs). -/

namespace Collatz.Floor43.Part114

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 32, 288, 160, 416, 96, 352, 224, 480, 272, 144, 400, 208, 464,
  48, 304, 176, 432, 112, 368, 240, 496, 24, 280, 152, 408, 88, 344, 216, 472, 56, 184, 440, 248,
  504, 4, 260, 68, 196, 452, 20, 276, 148, 404, 84, 340, 212, 468, 180, 436, 116, 372, 500, 22,
  278, 342, 214, 470, 182, 438, 14, 270, 398, 46, 302, 110, 366, 238, 494, 158, 414, 94, 350, 478,
  5, 261, 69, 197, 453, 149, 405, 85, 341, 213, 469, 117, 373, 501, 29, 285, 61, 317, 445, 125, 381]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 610, 617, 435, 0, 417, 618, 616, 0, 0, 795, 784, 421, 0, 431, 637, 683, 0, 0, 428, 444, 799,
  800, 0, 0, 647, 600, 962, 0, 968, 794, 786, 0, 0, 681, 621, 422, 0, 421, 622, 635, 0, 0, 796,
  814, 424, 410, 0, 0, 431, 449, 619, 0, 618, 416, 0, 423, 256, 239, 0, 0, 417, 418, 245, 0, 255,
  621, 603, 0, 0, 434, 412, 423, 0, 437, 608, 606, 0, 0, 796, 795, 638, 0, 638, 0, 780, 801, 610,
  0, 618, 615, 600, 0, 0, 438, 422, 241, 0, 244, 409, 425, 0, 0, 416, 413, 608, 0, 605, 406, 407,
  0, 612, 0, 603, 413, 415, 0, 265, 252, 0, 0, 418, 404, 408, 0, 411, 259, 251, 0, 436, 410, 0,
  594, 0, 662, 429, 423, 0, 248, 239, 0, 0, 416, 423, 415, 0, 407, 618, 630, 0, 0, 622, 632, 419,
  0, 415, 616, 659, 0, 0, 791, 783, 0, 253, 244, 430, 0, 431, 617, 663, 0, 0, 405, 429, 409, 409,
  0, 260, 0, 237, 426, 427, 0, 0, 430, 433, 424, 0, 410, 631, 646, 0, 241, 240, 0, 0, 427, 415,
  631, 631, 0, 0, 420, 415, 422, 416, 0, 412, 0, 425, 602, 624, 0, 624, 606, 0, 0, 813, 815, 423,
  0, 429, 635, 652, 0, 244, 249, 0, 0, 426, 416, 613, 0, 613, 428, 410, 0, 430, 0, 434, 428, 416,
  0, 0, 260, 250, 0, 433, 409, 611, 622, 0, 0, 411, 426, 433, 426, 0, 0, 624, 616, 622, 0, 646,
  433, 409, 0, 0, 623, 619, 813, 0, 834, 0, 617, 601, 436, 0, 419, 0, 410, 413, 423, 408, 0, 0,
  247, 242, 632, 0, 599, 410, 448, 0, 413, 0, 440, 245, 256, 0, 0, 417, 433]

theorem paths_eq : openPaths subDepth (top 114) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 114) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 7 10 11 12 15 16 20 21 22 25 26 27 29 30 31 34 35 38 40 43 44 45 49
  51 53 56 61 65 67 71 74 76 79 80 81 83 85 86 87 89 90 91 95 99 103 105
  107 109 113 115 121 123 127 132 134 136 142 144 147 148 151 152 155 157 160
  161 164 168 169 173 175 180 184 186 189 190 196 198 199 203 205 209 211 213
  214 217 218 219 222 223 229 231 233 235 239 241 247 249 250 254 256 260 261
  263 265 269 270 272 274 275 278 281 283 288 290 292 296 301 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 114) :=
  covered_of_runs_from hV (top_valid 114) paths_eq (by decide) (by decide)
    (fun i hi => a121 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part114
