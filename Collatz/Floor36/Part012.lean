import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 12 of 52 (118 runs). -/

namespace Collatz.Floor36.Part012

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 72, 40, 104, 24, 88, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 26,
  90, 122, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 94, 62, 126, 41, 105, 25, 57, 121, 5,
  69, 37, 101, 21, 85, 53, 117, 13, 77, 29, 93, 125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  240, 0, 251, 378, 364, 0, 0, 147, 174, 248, 0, 243, 256, 255, 0, 0, 394, 365, 356, 0, 384, 539,
  443, 0, 251, 0, 249, 349, 344, 0, 0, 242, 260, 237, 0, 254, 147, 159, 0, 0, 365, 353, 254, 0,
  247, 443, 482, 0, 0, 390, 375, 234, 0, 245, 152, 155, 0, 0, 280, 239, 357, 0, 358, 164, 165, 0,
  0, 254, 250, 0, 245, 253, 360, 0, 358, 0, 264, 251, 575, 0, 579, 474, 452, 0, 0, 461, 447, 361,
  0, 363, 243, 261, 0, 0, 349, 349, 359, 0, 368, 481, 457, 0, 0, 290, 265, 374, 0, 363, 347, 364,
  0, 0, 462, 448, 240, 261, 0, 0, 346, 364, 257, 0, 251, 0, 167, 158, 249, 0, 244, 256, 253, 0,
  256, 0, 239, 380, 360, 0, 0, 386, 362, 241, 0, 256, 463, 459, 0, 0, 377, 350, 248, 0, 262, 156,
  160, 0, 0, 252, 250, 360, 0, 354, 155, 176, 0, 0, 243, 266, 0, 256, 250, 386, 0, 355, 0, 236, 248]

theorem paths_eq : openPaths subDepth (top 12) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 12) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 51 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 60 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 63 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 72 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 76 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 78 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 80 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 81 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 99 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 100 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 104 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 107 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 109 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 113 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 115 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 135 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 139 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 144 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 145 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 148 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 150 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 162 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 167 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 171 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 175 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 12) :=
  covered_of_runs (top_valid 12) paths_eq (by decide) (by decide)
    (fun i hi => a58 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part012
