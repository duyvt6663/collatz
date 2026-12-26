import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 269 of 530 (188 runs). -/

namespace Collatz.Floor40.Part269

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 8, 72, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76,
  108, 60, 2, 66, 18, 50, 114, 74, 42, 106, 6, 38, 102, 86, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 85, 53, 117, 29, 93, 125, 3, 67, 35, 99, 19, 83, 51, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  348, 0, 300, 412, 396, 0, 0, 305, 308, 199, 0, 220, 311, 318, 0, 0, 231, 208, 206, 0, 211, 0,
  418, 460, 302, 0, 317, 210, 210, 0, 0, 325, 304, 520, 0, 495, 429, 429, 0, 0, 428, 410, 302, 0,
  331, 0, 221, 211, 304, 0, 330, 212, 241, 0, 0, 302, 308, 411, 0, 411, 301, 311, 0, 0, 217, 214,
  198, 0, 204, 306, 327, 0, 205, 0, 205, 206, 0, 200, 0, 316, 295, 202, 0, 223, 304, 0, 312, 0,
  416, 423, 309, 0, 302, 0, 202, 209, 293, 0, 311, 210, 215, 0, 225, 0, 217, 0, 222, 210, 296, 0,
  331, 0, 208, 205, 0, 206, 213, 312, 0, 322, 224, 201, 0, 0, 311, 321, 397, 0, 445, 323, 293, 0,
  0, 208, 205, 310, 0, 291, 433, 409, 0, 0, 512, 510, 411, 0, 424, 405, 431, 0, 0, 323, 311, 208,
  0, 215, 304, 303, 0, 0, 213, 204, 303, 0, 317, 311, 306, 0, 0, 418, 421, 219, 206, 0, 0, 295,
  320, 196, 0, 209, 0, 204, 243, 308, 0, 292, 0, 215, 205, 544, 0, 495, 416, 437, 0, 0, 408, 425,
  317, 0, 302, 223, 206, 0, 0, 299, 308, 322, 0, 305, 408, 410, 0, 0, 519, 506, 606, 0, 598, 517,
  512, 0, 0, 430, 422, 510, 0, 515, 398, 412, 0, 0, 423, 420, 317, 0, 293, 412, 394, 0, 0, 297,
  326, 205, 0, 207, 298, 300, 0, 0, 199, 218, 309, 0, 320, 0, 197, 221, 319, 0, 306, 408, 392, 0,
  0, 314, 299, 211, 0, 205, 396, 410, 0, 0, 513, 523, 320, 0, 306, 419, 419, 0]

theorem paths_eq : openPaths subDepth (top 269) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 269) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 37 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 146 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 147 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 148 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 166 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 170 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 181 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 185 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 193 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 196 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 197 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 200 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 205 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 207 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 210 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 211 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 214 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 215 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 216 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 218 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 219 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 220 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 223 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 224 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 225 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 227 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 232 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 246 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 254 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 258 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 261 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 265 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 269) :=
  covered_of_runs (top_valid 269) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part269
