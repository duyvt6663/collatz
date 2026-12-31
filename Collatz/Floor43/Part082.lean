import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 82 of 290 (174 runs). -/

namespace Collatz.Floor43.Part082

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  276, 148, 404, 212, 468, 116, 372, 332, 204, 460, 44, 300, 172, 428, 236, 492, 28, 284, 412, 92,
  348, 2, 130, 386, 194, 450, 18, 274, 146, 402, 82, 338, 210, 466, 50, 306, 434, 114, 370, 6, 262,
  70, 198, 454, 166, 422, 22, 278, 150, 406, 86, 342, 214, 470, 182, 438, 118, 374, 502, 142, 398,
  78, 334, 206, 46, 302, 174, 430, 110, 366, 238, 494, 30, 286, 158, 414, 94, 350, 222, 478, 62,
  318, 190, 446, 126, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  447, 0, 412, 438, 419, 0, 0, 626, 617, 0, 420, 447, 246, 0, 246, 0, 249, 249, 418, 0, 414, 0,
  415, 421, 440, 0, 403, 616, 613, 0, 0, 644, 626, 767, 0, 775, 427, 408, 0, 0, 633, 662, 0, 606,
  644, 417, 0, 421, 617, 608, 0, 0, 427, 419, 438, 449, 0, 0, 248, 263, 434, 0, 413, 0, 401, 417,
  617, 638, 0, 0, 414, 424, 0, 254, 242, 412, 0, 429, 608, 0, 600, 416, 441, 0, 0, 641, 607, 803,
  0, 796, 426, 412, 0, 0, 615, 625, 409, 0, 402, 265, 261, 0, 0, 615, 635, 414, 0, 399, 0, 404,
  411, 246, 0, 261, 412, 429, 0, 433, 0, 447, 244, 244, 0, 417, 417, 0, 621, 0, 630, 432, 420, 0,
  417, 401, 0, 0, 247, 248, 240, 240, 0, 0, 429, 421, 414, 0, 414, 628, 622, 0, 0, 617, 618, 434,
  0, 423, 622, 608, 0, 0, 813, 777, 0, 234, 265, 426, 0, 410, 642, 640, 0, 0, 421, 406, 421, 438,
  0, 427, 414, 0, 0, 269, 254, 418, 0, 408, 616, 624, 0, 0, 411, 424, 445, 432, 0, 0, 609, 604,
  784, 0, 804, 633, 619, 0, 0, 641, 618, 420, 0, 415, 246, 260, 0, 0, 430, 404, 605, 0, 625, 420,
  410, 0, 0, 611, 612, 806, 0, 787, 979, 982, 0, 0, 802, 795, 621, 0, 623, 782, 781, 0, 0, 612,
  607, 773, 0, 769, 399, 429, 0, 0, 634, 624, 423, 0, 439, 0, 618, 622, 413, 0, 425]

theorem paths_eq : openPaths subDepth (top 82) = paths := by decide +kernel

theorem paths_len : paths.length = 87 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 82) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 8 11 16 20 23 26 28 31 32 33 35 36 40 41 43 44 47 49 53 55 60 64 66
  67 71 75 78 80 82 86 87 89 90 94 95 98 103 104 107 110 114 117 121 126 128
  130 133 139 144 147 148 151 152 155 157 160 161 164 168 169 173 175 178 183
  186 187 191 193 197 198 200 201 202 205 206 209 214 216 218 220 224 225 227
  228 229 232 233 234 236 237 238 241 242 243 245 246 250 251 254 257 260 261

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 82) :=
  covered_of_runs_from hV (top_valid 82) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part082
