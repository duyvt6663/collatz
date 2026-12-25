import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 454 of 530 (96 runs). -/

namespace Collatz.Floor40.Part454

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 24, 56, 120, 36, 84, 52, 116, 1, 65, 33, 97, 17, 81, 49, 9, 73, 41, 105, 25,
  89, 57, 121, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 61, 3, 67, 35, 19, 83, 51, 115, 75, 43,
  107]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  413, 440, 0, 0, 302, 322, 326, 311, 0, 0, 194, 240, 330, 0, 308, 209, 211, 0, 208, 0, 204, 311,
  296, 0, 202, 205, 0, 200, 220, 0, 0, 311, 324, 218, 0, 204, 0, 310, 305, 416, 0, 451, 317, 303,
  0, 0, 206, 213, 309, 0, 302, 206, 218, 0, 0, 209, 197, 417, 417, 0, 0, 290, 319, 194, 0, 259,
  333, 297, 0, 0, 514, 540, 410, 0, 412, 409, 425, 0, 0, 331, 321, 202, 217, 0, 0, 311, 316, 229,
  0, 203, 299, 323, 0, 0, 397, 401, 313, 0, 297, 197, 204, 0, 0, 195, 204, 337, 0, 307, 0, 235,
  213, 0, 207, 202, 294, 314, 0, 0, 207, 195, 213, 0, 221, 0, 317, 328, 233, 0, 198, 406, 415, 0,
  0, 317, 310, 204, 201, 0, 0, 298, 297, 202, 0, 215]

theorem paths_eq : openPaths subDepth (top 454) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 454) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 139 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 454) :=
  covered_of_runs (top_valid 454) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part454
