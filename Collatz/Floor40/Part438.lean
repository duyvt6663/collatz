import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 438 of 530 (184 runs). -/

namespace Collatz.Floor40.Part438

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 28,
  92, 60, 2, 66, 34, 98, 18, 82, 114, 26, 58, 122, 1, 65, 33, 97, 17, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43,
  107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 209, 210, 215, 210, 0, 0, 340, 326, 404, 0, 441, 307, 307, 0, 0, 200, 213, 302, 0, 318, 408,
  443, 0, 0, 312, 297, 410, 0, 410, 526, 534, 0, 0, 298, 322, 406, 0, 404, 327, 305, 0, 0, 220,
  209, 307, 0, 322, 202, 241, 0, 0, 408, 420, 302, 0, 314, 206, 222, 0, 203, 0, 202, 310, 315, 0,
  0, 216, 203, 317, 0, 306, 218, 217, 0, 0, 222, 207, 413, 425, 0, 0, 298, 295, 203, 0, 231, 311,
  305, 0, 0, 193, 229, 314, 0, 313, 0, 214, 205, 217, 223, 0, 231, 0, 216, 313, 316, 0, 319, 0,
  313, 210, 228, 0, 0, 401, 421, 328, 0, 324, 196, 203, 0, 222, 0, 201, 303, 305, 0, 0, 225, 212,
  327, 0, 316, 318, 327, 0, 0, 427, 420, 422, 0, 424, 310, 320, 0, 0, 419, 408, 507, 0, 536, 320,
  314, 0, 0, 206, 218, 190, 0, 205, 0, 302, 309, 216, 0, 242, 413, 411, 0, 0, 313, 305, 203, 226,
  0, 0, 301, 335, 209, 0, 215, 0, 318, 348, 409, 0, 419, 299, 326, 0, 0, 209, 223, 408, 0, 408,
  533, 497, 0, 0, 303, 309, 426, 0, 418, 440, 400, 0, 0, 326, 299, 415, 0, 405, 527, 509, 0, 0,
  600, 580, 514, 0, 509, 401, 421, 0, 0, 498, 494, 206, 198, 0, 0, 304, 295, 205, 0, 213, 304, 302,
  0, 0, 430, 414, 303, 0, 311, 209, 207, 0, 0, 311, 328, 412, 0, 435, 489, 507, 0, 0, 418, 408,
  428, 0, 435, 328, 321, 0, 0, 201, 204, 323, 0, 302]

theorem paths_eq : openPaths subDepth (top 438) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 438) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 140 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 141 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 150 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 152 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 153 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 161 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 168 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 169 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 173 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 185 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 188 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 190 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 195 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 197 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 199 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 206 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 207 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 208 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 212 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 215 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 216 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 217 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 220 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 221 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 222 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 224 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 225 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 226 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 229 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 230 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 232 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 237 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 241 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 245 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 248 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 253 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 255 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 257 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 258 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 259 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 262 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 263 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 264 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 268 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 273 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 276 := forall_lt_chunk a97 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 438) :=
  covered_of_runs (top_valid 438) paths_eq (by decide) (by decide)
    (fun i hi => a98 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part438
