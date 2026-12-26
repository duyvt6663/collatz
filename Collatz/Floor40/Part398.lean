import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 398 of 530 (96 runs). -/

namespace Collatz.Floor40.Part398

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 48, 112, 72, 40, 104, 4, 36, 100, 84, 1, 65, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 85, 117, 109, 29, 61, 125, 3, 67, 35, 99, 83, 51, 115, 27, 91,
  123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  308, 0, 310, 209, 217, 0, 336, 319, 0, 419, 0, 428, 308, 302, 0, 199, 0, 210, 304, 292, 0, 0,
  215, 221, 200, 203, 0, 217, 0, 206, 307, 305, 0, 200, 0, 213, 206, 220, 0, 0, 298, 307, 195, 228,
  0, 0, 209, 206, 310, 0, 312, 308, 303, 0, 0, 414, 396, 402, 0, 403, 504, 496, 0, 0, 298, 299,
  402, 0, 427, 324, 314, 0, 0, 215, 206, 414, 0, 425, 311, 301, 0, 0, 412, 414, 303, 0, 314, 211,
  196, 0, 0, 309, 297, 208, 0, 220, 298, 312, 0, 210, 0, 217, 213, 218, 0, 0, 209, 208, 229, 211,
  0, 0, 309, 324, 207, 0, 210, 317, 325, 0, 0, 300, 300, 412, 0, 415, 0, 201, 209, 312, 0, 315,
  203, 214, 0, 212, 0, 201, 307, 310, 0, 205, 0, 203]

theorem paths_eq : openPaths subDepth (top 398) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 398) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 75 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 77 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 83 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 91 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 102 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 107 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 112 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 118 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 122 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 125 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 131 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 135 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 139 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 144 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 398) :=
  covered_of_runs (top_valid 398) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part398
