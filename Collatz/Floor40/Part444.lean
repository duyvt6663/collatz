import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 444 of 530 (184 runs). -/

namespace Collatz.Floor40.Part444

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  20, 84, 116, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 90,
  58, 122, 102, 22, 54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 107, 27, 91, 59, 123, 7, 71, 39, 15, 79, 47, 111, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  207, 0, 203, 296, 303, 0, 222, 0, 213, 0, 194, 225, 315, 0, 307, 221, 210, 0, 0, 293, 309, 460,
  0, 403, 315, 331, 0, 0, 231, 215, 414, 0, 399, 502, 525, 0, 0, 318, 360, 407, 0, 404, 338, 316,
  0, 0, 219, 214, 435, 0, 446, 299, 310, 0, 0, 216, 224, 301, 0, 298, 302, 297, 0, 0, 409, 415,
  208, 204, 0, 0, 297, 310, 203, 0, 210, 223, 216, 0, 0, 203, 202, 204, 214, 0, 0, 304, 304, 205,
  0, 200, 313, 317, 0, 221, 0, 200, 201, 207, 0, 0, 309, 303, 324, 0, 295, 408, 396, 0, 0, 308,
  293, 214, 0, 205, 221, 219, 0, 315, 0, 313, 225, 221, 0, 0, 439, 427, 311, 0, 298, 506, 505, 0,
  0, 424, 417, 410, 0, 399, 322, 307, 0, 0, 214, 221, 295, 0, 313, 306, 296, 0, 0, 406, 415, 406,
  0, 409, 499, 518, 0, 0, 312, 311, 412, 0, 411, 417, 408, 0, 0, 498, 514, 511, 0, 506, 615, 601,
  0, 0, 329, 306, 426, 0, 421, 521, 512, 0, 0, 398, 429, 413, 0, 424, 308, 317, 0, 0, 208, 207,
  293, 0, 338, 302, 298, 0, 0, 400, 410, 318, 0, 301, 211, 206, 0, 0, 411, 417, 501, 0, 529, 321,
  304, 0, 0, 391, 409, 204, 0, 236, 304, 299, 0, 210, 0, 213, 213, 203, 0, 0, 308, 320, 304, 0,
  327, 411, 391, 0, 0, 308, 312, 206, 0, 206, 205, 224, 0, 450, 425, 0, 0, 304, 309, 224, 0, 200,
  318, 306, 0, 0, 214, 209, 312, 0, 313, 0, 216, 196]

theorem paths_eq : openPaths subDepth (top 444) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 444) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 19 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 133 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 135 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 139 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 144 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 147 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 151 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 153 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 155 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 156 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 157 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 160 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 162 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 164 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 165 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 166 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 169 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 170 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 171 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 173 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 174 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 175 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 178 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 180 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 182 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 191 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 193 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 198 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 201 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 206 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 209 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 214 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 215 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 216 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 218 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 219 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 223 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 225 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 234 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 244 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 255 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 256 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 264 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 268 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 272 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 444) :=
  covered_of_runs (top_valid 444) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part444
