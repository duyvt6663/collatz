import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 243 of 530 (188 runs). -/

namespace Collatz.Floor40.Part243

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 28, 92,
  60, 124, 66, 34, 98, 18, 6, 38, 102, 78, 46, 110, 62, 126, 1, 65, 33, 97, 17, 49, 113, 25, 89,
  57, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 125, 3, 67, 35, 99, 19, 83, 51, 11,
  75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 205, 223, 201, 226, 0, 0, 302, 314, 398, 0, 394, 348, 311, 0, 0, 201, 218, 305, 0, 307, 300,
  300, 0, 0, 234, 205, 203, 0, 206, 0, 205, 200, 320, 0, 310, 412, 408, 0, 0, 303, 300, 195, 0,
  209, 397, 417, 0, 0, 499, 512, 308, 0, 301, 402, 407, 0, 0, 226, 206, 308, 0, 310, 0, 225, 222,
  197, 0, 220, 295, 320, 0, 0, 321, 326, 401, 0, 416, 0, 200, 224, 307, 0, 328, 212, 204, 0, 0,
  202, 230, 0, 210, 209, 212, 209, 0, 0, 310, 338, 0, 308, 310, 324, 0, 337, 408, 407, 0, 325, 302,
  0, 0, 207, 199, 301, 0, 300, 210, 200, 0, 0, 437, 446, 310, 0, 310, 224, 214, 0, 233, 0, 202,
  307, 334, 0, 296, 0, 309, 202, 205, 0, 0, 210, 208, 398, 441, 0, 0, 312, 311, 399, 0, 429, 522,
  540, 0, 0, 303, 310, 399, 0, 406, 304, 315, 0, 0, 212, 204, 405, 0, 432, 306, 317, 0, 0, 229,
  198, 316, 0, 337, 199, 200, 0, 0, 318, 308, 213, 214, 0, 0, 302, 297, 446, 0, 393, 303, 303, 0,
  0, 199, 213, 312, 0, 322, 203, 199, 0, 0, 203, 197, 397, 414, 0, 0, 303, 314, 206, 0, 202, 310,
  300, 0, 0, 491, 498, 429, 0, 398, 415, 417, 0, 0, 331, 322, 620, 0, 600, 497, 516, 0, 0, 428,
  459, 512, 0, 503, 411, 401, 0, 0, 482, 521, 309, 0, 312, 401, 417, 0, 0, 308, 308, 201, 0, 225,
  398, 410, 0, 0, 313, 319, 312, 0, 313, 407, 424, 0, 0, 493, 515, 408, 0, 415]

theorem paths_eq : openPaths subDepth (top 243) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 243) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 125 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 133 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 137 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 152 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 153 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 163 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 170 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 172 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 180 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 190 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 194 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 196 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 201 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 204 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 209 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 211 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 215 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 223 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 224 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 225 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 227 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 228 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 229 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 233 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 234 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 236 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 237 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 238 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 241 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 242 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 243 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 245 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 246 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 247 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 250 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 252 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 264 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 265 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 269 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 277 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 243) :=
  covered_of_runs (top_valid 243) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part243
