import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 184 of 530 (96 runs). -/

namespace Collatz.Floor40.Part184

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 66, 18, 82, 114, 74, 42, 106, 26, 90, 58, 122, 6, 70,
  38, 102, 22, 86, 54, 14, 78, 46, 110, 30, 94, 62, 126, 41, 89, 57, 121, 5, 69, 101, 21, 85, 29,
  61, 125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  208, 0, 223, 332, 299, 0, 0, 213, 207, 294, 0, 310, 209, 207, 0, 0, 216, 205, 298, 317, 0, 0,
  208, 218, 415, 0, 417, 326, 320, 0, 203, 218, 0, 217, 222, 0, 0, 300, 306, 214, 209, 0, 204, 0,
  209, 301, 296, 0, 0, 210, 209, 309, 0, 323, 416, 410, 0, 0, 305, 331, 222, 0, 218, 322, 308, 0,
  0, 418, 402, 319, 0, 302, 206, 199, 0, 0, 306, 325, 209, 0, 211, 209, 219, 0, 395, 0, 427, 297,
  312, 0, 0, 210, 209, 318, 0, 317, 497, 505, 0, 0, 404, 397, 416, 0, 412, 302, 320, 0, 206, 0,
  204, 221, 0, 203, 295, 297, 0, 0, 216, 193, 412, 0, 405, 337, 296, 0, 300, 0, 296, 198, 206, 0,
  0, 302, 317, 225, 0, 200, 0, 209, 209, 325, 0, 314]

theorem paths_eq : openPaths subDepth (top 184) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 184) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 96 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 97 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 100 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 184) :=
  covered_of_runs (top_valid 184) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part184
