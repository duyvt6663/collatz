import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 174 of 290 (174 runs). -/

namespace Collatz.Floor43.Part174

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 132, 388, 196, 452, 36, 164, 420, 52, 308, 116, 244, 500, 76, 332, 172, 428, 108, 364,
  492, 10, 266, 138, 74, 330, 42, 298, 170, 426, 106, 362, 234, 490, 154, 410, 90, 346, 218, 6,
  262, 134, 390, 70, 326, 198, 454, 38, 294, 422, 102, 358, 22, 278, 150, 406, 342, 214, 470, 54,
  310, 182, 438, 118, 374, 246, 502, 142, 398, 78, 334, 206, 46, 302, 174, 430, 110, 366, 238, 494,
  286, 158, 414, 222, 478, 126, 382]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  780, 772, 0, 0, 637, 606, 604, 0, 630, 402, 448, 0, 418, 419, 0, 0, 606, 648, 433, 0, 411, 0,
  608, 633, 433, 0, 424, 425, 438, 0, 0, 241, 258, 0, 415, 422, 623, 600, 0, 0, 403, 413, 437, 405,
  0, 0, 247, 241, 258, 250, 0, 0, 423, 416, 600, 0, 618, 409, 409, 0, 411, 0, 415, 417, 431, 0, 0,
  619, 610, 436, 0, 417, 0, 405, 421, 256, 0, 246, 606, 0, 661, 407, 418, 0, 0, 246, 253, 422, 0,
  409, 791, 799, 0, 0, 603, 652, 610, 0, 622, 407, 415, 0, 421, 406, 0, 0, 252, 250, 408, 0, 432,
  607, 625, 0, 0, 428, 422, 614, 0, 609, 412, 421, 0, 0, 627, 614, 781, 0, 787, 421, 419, 0, 0,
  649, 626, 412, 0, 423, 262, 250, 0, 0, 631, 601, 425, 0, 406, 0, 440, 430, 239, 0, 240, 424, 431,
  0, 808, 804, 0, 0, 623, 629, 615, 0, 601, 413, 444, 0, 421, 0, 429, 423, 420, 0, 0, 640, 628,
  802, 0, 782, 960, 948, 0, 0, 825, 804, 626, 0, 631, 792, 834, 0, 0, 622, 600, 620, 0, 626, 432,
  449, 0, 413, 425, 0, 0, 255, 242, 420, 0, 406, 627, 617, 0, 0, 421, 426, 450, 426, 0, 0, 612,
  647, 778, 0, 817, 614, 617, 0, 0, 608, 614, 399, 0, 450, 245, 258, 0, 0, 412, 443, 416, 441, 0,
  0, 440, 419, 596, 0, 597, 421, 0, 426, 237, 282, 0, 238, 0, 248, 428, 424, 0]

theorem paths_eq : openPaths subDepth (top 174) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 174) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  1 4 5 6 8 10 13 17 20 23 26 28 34 36 37 41 43 49 54 56 58 62 64 68 71
  74 78 80 82 87 90 91 94 95 96 98 100 103 108 111 112 116 119 121 125 126
  128 129 133 134 137 142 143 146 149 153 156 157 160 161 162 164 166 170 172
  176 177 179 180 181 184 185 186 188 189 190 193 194 195 197 199 202 207 210
  211 215 217 221 222 224 225 226 229 230 233 238 240 244 246 248 251 255 259
  261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 174) :=
  covered_of_runs_from hV (top_valid 174) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part174
