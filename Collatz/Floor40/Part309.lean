import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 309 of 530 (184 runs). -/

namespace Collatz.Floor40.Part309

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 16, 80, 48, 112, 72, 40, 104, 24, 4, 68, 36, 100, 20, 84, 52, 116, 12, 44, 108, 28,
  92, 60, 124, 6, 70, 38, 14, 78, 46, 110, 30, 94, 126, 1, 65, 33, 97, 17, 81, 49, 89, 57, 121, 5,
  69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 99, 83, 51, 115, 11, 75,
  43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  298, 322, 0, 0, 216, 207, 210, 0, 219, 0, 297, 300, 210, 0, 209, 408, 420, 0, 0, 299, 311, 211,
  216, 0, 0, 301, 306, 206, 0, 206, 202, 242, 0, 0, 217, 228, 304, 0, 327, 302, 304, 0, 0, 412,
  411, 414, 0, 404, 292, 318, 0, 0, 419, 406, 509, 0, 537, 197, 220, 0, 204, 0, 234, 304, 302, 0,
  0, 408, 397, 329, 0, 308, 202, 205, 0, 0, 302, 332, 300, 317, 0, 0, 223, 209, 211, 0, 202, 420,
  0, 402, 310, 327, 0, 0, 206, 216, 308, 0, 317, 206, 200, 0, 0, 303, 298, 202, 224, 0, 0, 305,
  311, 470, 0, 402, 323, 312, 0, 0, 206, 229, 299, 0, 310, 206, 207, 0, 0, 196, 199, 221, 0, 219,
  316, 321, 0, 0, 218, 206, 492, 0, 506, 422, 414, 0, 0, 405, 400, 310, 0, 308, 213, 212, 0, 0,
  316, 309, 302, 0, 298, 391, 398, 0, 0, 303, 306, 207, 0, 209, 422, 421, 0, 0, 307, 322, 215, 0,
  207, 0, 193, 205, 327, 0, 302, 210, 218, 0, 0, 318, 305, 318, 0, 314, 402, 404, 0, 205, 0, 201,
  309, 317, 0, 0, 216, 202, 307, 0, 297, 232, 221, 0, 0, 409, 410, 339, 0, 302, 326, 330, 0, 0,
  441, 406, 494, 0, 501, 410, 415, 0, 0, 515, 528, 407, 0, 409, 607, 589, 0, 0, 503, 492, 430, 0,
  440, 314, 315, 0, 0, 400, 420, 490, 0, 492, 315, 312, 0, 0, 416, 424, 309, 0, 313, 196, 214, 0,
  0, 400, 412, 499, 0, 517, 308, 311, 0, 0, 424, 408]

theorem paths_eq : openPaths subDepth (top 309) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 309) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 47 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 53 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 123 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 138 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 140 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 141 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 142 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 145 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 163 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 169 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 178 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 189 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 193 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 197 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 199 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 204 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 207 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 211 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 212 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 215 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 217 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 221 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 222 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 224 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 225 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 226 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 229 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 230 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 231 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 233 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 234 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 235 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 238 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 239 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 240 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 242 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 244 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 248 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 249 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 252 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 265 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 270 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 274 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 276 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 309) :=
  covered_of_runs (top_valid 309) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part309
