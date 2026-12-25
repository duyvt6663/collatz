import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 36 of 530 (188 runs). -/

namespace Collatz.Floor40.Part036

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 44, 108, 28, 92, 60, 124, 18, 50, 114, 10, 74, 106, 26, 90, 58, 122, 6, 70, 38, 102, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 81, 9, 73, 41, 105, 89, 57, 121, 69, 37, 101,
  21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 107, 27, 59, 123, 7, 71, 39, 23, 87, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  403, 409, 0, 0, 488, 493, 517, 0, 508, 593, 611, 0, 0, 305, 314, 413, 0, 402, 514, 504, 0, 0,
  418, 436, 414, 0, 445, 307, 294, 0, 0, 213, 223, 313, 0, 315, 503, 521, 0, 0, 415, 415, 412, 0,
  416, 315, 285, 0, 0, 207, 224, 341, 0, 303, 324, 304, 0, 0, 396, 424, 421, 0, 407, 301, 311, 0,
  0, 411, 394, 509, 0, 539, 215, 204, 0, 202, 0, 206, 313, 308, 0, 0, 417, 416, 314, 0, 301, 198,
  198, 0, 0, 319, 321, 220, 212, 0, 204, 0, 212, 327, 301, 0, 0, 212, 215, 321, 0, 313, 0, 211,
  204, 218, 0, 205, 314, 299, 0, 0, 312, 323, 426, 0, 460, 208, 214, 0, 0, 309, 295, 321, 0, 340,
  405, 402, 0, 202, 0, 215, 313, 303, 0, 0, 200, 220, 300, 0, 298, 217, 205, 0, 0, 394, 422, 318,
  0, 298, 317, 332, 0, 0, 409, 466, 548, 0, 508, 414, 426, 0, 0, 218, 201, 230, 206, 0, 0, 295,
  313, 200, 214, 0, 210, 203, 0, 0, 301, 314, 332, 0, 317, 416, 399, 0, 209, 0, 220, 309, 332, 0,
  0, 203, 209, 218, 224, 0, 0, 300, 311, 233, 0, 221, 308, 320, 0, 0, 417, 435, 326, 0, 298, 206,
  203, 0, 0, 301, 310, 409, 0, 402, 500, 525, 0, 0, 415, 435, 399, 0, 413, 301, 306, 0, 0, 202,
  216, 300, 0, 316, 207, 0, 232, 203, 226, 0, 202, 0, 225, 315, 306, 0, 0, 299, 318, 436, 0, 403,
  292, 309, 0, 302, 0, 315, 220, 200, 0, 225, 0, 212, 322, 289, 0, 0, 195, 210]

theorem paths_eq : openPaths subDepth (top 36) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 36) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 10 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 13 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 19 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 28 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 33 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 36 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 37 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 40 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 41 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 42 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 44 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 46 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 51 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 54 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 58 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 59 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 60 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 62 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 64 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 68 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 69 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 71 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 73 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 78 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 82 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 83 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 86 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 91 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 105 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 119 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 122 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 131 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 133 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 137 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 147 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 152 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 161 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 165 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 166 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 177 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 181 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 185 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 188 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 194 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 196 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 201 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 210 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 215 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 218 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 223 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 225 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 227 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 228 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 229 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 232 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 234 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 236 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 238 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 243 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 246 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 250 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 255 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 259 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 261 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 263 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 265 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 269 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 273 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 277 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 282 := forall_lt_chunk a103 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 36) :=
  covered_of_runs (top_valid 36) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part036
