import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 5 of 52 (118 runs). -/

namespace Collatz.Floor36.Part005

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 80, 48, 8, 72, 40, 104, 24, 88, 56, 120, 2, 66, 98, 50, 114, 10, 74, 42, 106, 26, 90,
  58, 122, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 17, 81, 5,
  69, 101, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  238, 249, 0, 0, 152, 151, 0, 355, 350, 281, 0, 254, 254, 251, 0, 151, 0, 156, 255, 250, 0, 0,
  368, 365, 240, 0, 240, 348, 351, 0, 0, 438, 458, 375, 0, 396, 262, 240, 0, 276, 0, 243, 375, 342,
  0, 286, 0, 265, 244, 0, 251, 144, 164, 0, 0, 467, 451, 387, 0, 366, 279, 267, 0, 0, 361, 349,
  248, 0, 249, 352, 356, 0, 0, 151, 147, 249, 0, 245, 0, 247, 258, 375, 0, 376, 244, 251, 0, 0,
  352, 379, 451, 0, 455, 349, 365, 0, 0, 239, 242, 458, 0, 465, 362, 347, 0, 0, 455, 467, 564, 0,
  563, 346, 369, 0, 0, 444, 455, 355, 0, 373, 257, 270, 0, 0, 243, 267, 250, 263, 0, 0, 354, 376,
  143, 0, 152, 239, 247, 0, 256, 0, 275, 383, 375, 0, 262, 0, 239, 243, 0, 240, 162, 161, 0, 0,
  465, 450, 351, 0, 364, 250, 245, 0, 0, 348, 346, 276, 0, 242, 348, 365, 0, 0, 159, 154, 239, 0,
  244]

theorem paths_eq : openPaths subDepth (top 5) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 5) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 7 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 57 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 60 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 73 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 79 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 81 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 88 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 108 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 110 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 111 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 115 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 116 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 117 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 132 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 144 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 155 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 156 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 163 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 165 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 168 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 172 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 5) :=
  covered_of_runs (top_valid 5) paths_eq (by decide) (by decide)
    (fun i hi => a58 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part005
