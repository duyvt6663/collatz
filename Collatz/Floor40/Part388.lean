import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 388 of 530 (188 runs). -/

namespace Collatz.Floor40.Part388

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 54, 118, 30, 94, 62, 1, 65, 33, 97, 17, 81, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 125, 3, 67, 83, 51, 115, 11, 43, 107, 71, 39, 103,
  23]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 298, 320, 422, 0, 429, 533, 506, 0, 0, 400, 423, 418, 0, 429, 356, 296, 0, 0, 204, 214, 294,
  0, 294, 318, 306, 0, 0, 419, 431, 295, 0, 320, 204, 209, 0, 0, 317, 306, 217, 0, 203, 232, 203,
  0, 435, 0, 449, 506, 494, 0, 0, 312, 315, 409, 0, 421, 326, 335, 0, 0, 244, 203, 437, 0, 403,
  318, 313, 0, 0, 630, 595, 557, 0, 503, 400, 408, 0, 0, 518, 491, 413, 0, 407, 519, 500, 0, 0,
  327, 303, 408, 0, 410, 213, 204, 0, 222, 0, 199, 310, 305, 0, 0, 424, 436, 312, 0, 307, 195, 209,
  0, 0, 305, 298, 406, 0, 421, 324, 308, 0, 0, 413, 402, 489, 0, 491, 361, 324, 0, 0, 420, 409,
  287, 0, 323, 202, 204, 0, 0, 310, 333, 203, 0, 202, 413, 410, 0, 0, 291, 322, 213, 0, 212, 0,
  220, 211, 312, 0, 307, 0, 343, 304, 201, 0, 214, 202, 212, 0, 403, 0, 407, 317, 310, 0, 0, 224,
  201, 299, 0, 306, 206, 201, 0, 0, 315, 299, 201, 226, 0, 0, 323, 307, 412, 0, 418, 319, 314, 0,
  0, 207, 195, 420, 0, 428, 507, 506, 0, 0, 315, 305, 415, 0, 420, 225, 193, 0, 201, 0, 218, 295,
  326, 0, 0, 416, 408, 310, 0, 326, 231, 207, 0, 0, 319, 316, 307, 0, 306, 210, 206, 0, 0, 222,
  196, 208, 201, 0, 0, 224, 204, 325, 0, 311, 337, 305, 0, 0, 307, 316, 403, 0, 403, 214, 206, 0,
  216, 0, 207, 303, 308, 0, 209, 219, 0, 0, 305, 321, 230, 0, 206, 203, 212, 0]

theorem paths_eq : openPaths subDepth (top 388) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 388) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 16 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 39 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 43 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 48 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 49 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 52 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 56 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 58 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 63 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 65 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 67 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 70 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 71 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 72 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 74 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 75 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 76 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 79 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 80 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 81 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 83 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 84 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 85 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 88 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 90 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 92 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 99 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 103 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 104 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 107 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 112 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 114 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 116 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 118 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 122 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 123 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 125 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 126 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 130 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 131 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 134 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 139 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 141 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 144 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 145 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 149 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 154 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 158 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 161 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 165 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 168 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 170 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 172 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 177 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 180 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 192 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 196 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 201 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 203 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 204 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 205 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 208 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 210 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 212 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 214 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 219 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 223 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 224 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 227 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 232 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 234 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 237 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 242 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 247 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 251 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 253 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 257 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 260 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 262 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 267 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 270 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 275 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 279 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 282 := forall_lt_chunk a103 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 388) :=
  covered_of_runs (top_valid 388) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part388
