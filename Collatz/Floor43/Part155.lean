import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 155 of 290 (174 runs). -/

namespace Collatz.Floor43.Part155

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 448, 288, 160, 416, 224, 480, 16, 272, 144, 400, 80, 336, 208,
  48, 304, 176, 432, 112, 368, 240, 496, 8, 264, 72, 200, 456, 40, 296, 168, 424, 104, 360, 232,
  488, 24, 280, 152, 88, 344, 248, 504, 4, 132, 388, 196, 452, 36, 292, 164, 420, 100, 356, 228,
  484, 20, 276, 84, 212, 468, 198, 454, 38, 294, 358, 230, 486, 174, 430, 110, 366, 494, 30, 286,
  414, 62, 318, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  618, 0, 608, 783, 817, 0, 0, 416, 412, 605, 0, 606, 449, 413, 0, 0, 245, 257, 629, 0, 605, 416,
  430, 0, 413, 0, 410, 409, 429, 0, 0, 615, 619, 0, 410, 415, 243, 0, 257, 597, 607, 0, 0, 432,
  422, 604, 0, 600, 799, 799, 0, 0, 427, 418, 616, 0, 621, 429, 414, 0, 790, 0, 817, 625, 631, 0,
  0, 987, 967, 777, 0, 796, 628, 600, 0, 0, 440, 413, 631, 0, 601, 793, 800, 0, 0, 415, 420, 248,
  0, 266, 400, 0, 403, 0, 649, 642, 422, 0, 422, 801, 765, 0, 0, 613, 614, 636, 0, 648, 423, 407,
  0, 0, 246, 244, 437, 0, 410, 422, 421, 0, 0, 601, 605, 421, 0, 415, 609, 614, 0, 0, 423, 406,
  439, 411, 0, 0, 238, 239, 0, 435, 429, 263, 0, 251, 413, 405, 0, 626, 0, 604, 423, 463, 0, 244,
  243, 0, 0, 424, 417, 266, 0, 256, 427, 414, 0, 0, 416, 429, 641, 0, 608, 617, 614, 0, 0, 440,
  415, 617, 0, 608, 827, 784, 0, 0, 477, 437, 263, 0, 254, 416, 0, 416, 0, 605, 646, 430, 0, 419,
  278, 0, 248, 427, 420, 0, 0, 251, 245, 427, 0, 414, 403, 404, 0, 0, 417, 413, 588, 0, 617, 249,
  0, 250, 425, 410, 0, 0, 640, 637, 428, 0, 420, 0, 419, 405, 641, 0, 648, 422, 479, 0, 426, 0,
  435, 0, 403, 408, 626, 0, 608, 598, 0, 638, 783, 779, 0, 0, 406, 416, 606, 0, 643]

theorem paths_eq : openPaths subDepth (top 155) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 155) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 4 7 9 11 13 18 20 22 26 28 32 35 39 40 44 47 48 49 52 54 56 58 60
  62 63 64 67 68 69 71 72 73 77 80 81 82 85 89 94 95 98 99 100 103 104 105
  107 109 114 117 121 122 125 127 131 133 139 143 147 149 151 157 161 166 168
  170 171 172 176 179 180 181 184 186 191 194 197 201 206 210 214 216 218 222
  226 227 230 233 236 238 242 245 248 249 251 252 253 256 258 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 155) :=
  covered_of_runs_from hV (top_valid 155) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part155
