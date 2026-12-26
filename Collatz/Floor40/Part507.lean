import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 507 of 530 (188 runs). -/

namespace Collatz.Floor40.Part507

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 4, 20, 84, 52, 12, 44, 108, 28, 92,
  60, 124, 18, 50, 114, 10, 74, 90, 58, 122, 78, 46, 110, 30, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  41, 105, 25, 89, 57, 121, 69, 37, 101, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  403, 412, 0, 0, 317, 296, 402, 0, 399, 521, 499, 0, 0, 299, 305, 404, 0, 428, 298, 323, 0, 0,
  200, 213, 472, 0, 397, 315, 308, 0, 0, 205, 206, 314, 0, 309, 207, 202, 0, 0, 301, 318, 210, 207,
  0, 0, 210, 207, 313, 0, 332, 209, 208, 0, 0, 214, 201, 210, 207, 0, 221, 0, 196, 320, 310, 0, 0,
  407, 411, 314, 0, 306, 209, 208, 0, 0, 315, 317, 207, 199, 0, 198, 0, 206, 310, 311, 0, 0, 202,
  202, 297, 0, 319, 303, 322, 0, 0, 300, 305, 406, 0, 408, 216, 210, 0, 0, 302, 325, 205, 0, 207,
  207, 205, 0, 0, 210, 200, 300, 0, 320, 316, 305, 0, 0, 420, 445, 418, 0, 409, 323, 306, 0, 0,
  411, 431, 523, 0, 486, 204, 197, 0, 214, 0, 202, 316, 305, 0, 0, 443, 423, 323, 0, 336, 207, 204,
  0, 0, 308, 321, 214, 213, 0, 0, 307, 296, 198, 0, 220, 0, 312, 324, 214, 0, 233, 409, 405, 0, 0,
  311, 315, 203, 0, 215, 0, 235, 210, 298, 0, 296, 434, 397, 0, 0, 300, 326, 415, 0, 408, 513, 520,
  0, 0, 606, 615, 513, 0, 484, 421, 445, 0, 0, 515, 514, 428, 0, 422, 507, 498, 0, 0, 333, 320,
  425, 0, 412, 299, 307, 0, 0, 209, 223, 479, 0, 414, 321, 313, 0, 0, 316, 294, 411, 0, 396, 529,
  529, 0, 0, 421, 426, 396, 0, 416, 308, 319, 0, 0, 213, 216, 296, 0, 315, 300, 312, 0, 0, 401,
  413, 301, 0, 319, 208, 207, 0, 0, 293, 302, 204, 0, 223, 208, 221, 0]

theorem paths_eq : openPaths subDepth (top 507) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 507) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 14 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 24 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 26 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 33 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 46 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 63 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 76 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 83 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 121 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 126 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 137 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 139 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 148 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 149 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 152 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 157 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 159 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 164 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 169 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 171 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 174 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 190 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 194 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 197 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 198 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 199 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 202 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 204 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 206 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 207 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 208 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 211 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 212 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 213 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 215 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 216 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 217 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 220 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 222 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 224 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 226 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 231 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 233 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 235 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 239 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 242 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 243 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 244 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 249 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 251 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 253 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 261 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 265 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 269 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 507) :=
  covered_of_runs (top_valid 507) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part507
