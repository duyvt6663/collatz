import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 180 of 530 (238 runs). -/

namespace Collatz.Floor40.Part180

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 117, 29, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  396, 411, 0, 0, 327, 328, 220, 0, 207, 335, 324, 0, 0, 503, 493, 403, 0, 413, 425, 413, 0, 0,
  296, 325, 308, 0, 333, 410, 420, 0, 0, 479, 496, 409, 0, 411, 496, 519, 0, 0, 625, 598, 509, 0,
  496, 408, 413, 0, 0, 407, 442, 529, 0, 503, 512, 520, 0, 0, 612, 602, 299, 0, 317, 413, 399, 0,
  0, 503, 488, 404, 0, 414, 427, 429, 0, 0, 490, 514, 504, 0, 488, 609, 615, 0, 0, 579, 607, 516,
  0, 479, 625, 613, 0, 0, 731, 734, 394, 0, 420, 317, 307, 0, 0, 203, 205, 309, 0, 289, 210, 195,
  0, 0, 298, 333, 206, 214, 0, 0, 307, 310, 415, 0, 411, 324, 297, 0, 0, 237, 212, 406, 0, 419,
  518, 533, 0, 0, 292, 304, 409, 0, 408, 548, 523, 0, 0, 612, 597, 513, 0, 515, 408, 444, 0, 0,
  503, 528, 420, 0, 424, 406, 399, 0, 0, 317, 300, 211, 0, 205, 325, 318, 0, 0, 306, 311, 451, 0,
  414, 436, 443, 0, 0, 314, 300, 400, 0, 412, 521, 495, 0, 0, 221, 197, 302, 0, 298, 0, 208, 198,
  213, 0, 211, 311, 302, 0, 0, 309, 316, 425, 0, 399, 393, 451, 0, 0, 520, 494, 312, 0, 300, 421,
  436, 0, 0, 300, 296, 204, 0, 198, 394, 411, 0, 0, 313, 311, 416, 0, 404, 334, 305, 0, 0, 204,
  208, 304, 0, 331, 197, 206, 0, 0, 305, 316, 221, 200, 0, 210, 0, 211, 0, 213, 209, 302, 0, 310,
  306, 311, 0, 0, 433, 410, 493, 0, 510, 399, 418, 0, 0, 436, 396, 298, 0, 304, 206, 215, 0, 0,
  316, 306, 437, 0, 426, 510, 516, 0, 0, 505, 487, 622, 0, 593, 300, 313, 0, 0, 398, 420, 496, 0,
  511, 412, 460, 0, 0, 325, 296, 212, 0, 215, 403, 445, 0, 0, 311, 298, 216, 0, 201, 0, 213, 222,
  323, 0, 318, 199, 205, 0, 0, 298, 301, 330, 0, 314, 425, 409, 0, 0, 401, 420, 317, 0, 306, 430,
  415, 0, 0, 501, 503]

theorem paths_eq : openPaths subDepth (top 180) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 180) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 19 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 31 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 33 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 35 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 36 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 37 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 40 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 44 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 45 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 46 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 49 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 50 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 51 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 53 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 54 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 55 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 58 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 59 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 60 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 63 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 64 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 67 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 68 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 69 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 71 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 72 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 73 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 76 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 77 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 78 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 80 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 81 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 82 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 85 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 86 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 87 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 89 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 90 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 91 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 94 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 95 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 96 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 98 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 100 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 105 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 108 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 113 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 118 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 120 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 122 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 124 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 129 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 131 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 132 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 133 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 136 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 138 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 140 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 141 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 142 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 145 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 146 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 147 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 149 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 150 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 151 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 154 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 155 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 156 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 158 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 159 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 160 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 164 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 168 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 172 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 174 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 176 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 177 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 178 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 182 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 185 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 186 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 187 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 191 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 196 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 200 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 202 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 206 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 209 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 211 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 214 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 215 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 216 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 219 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 220 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 224 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 228 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 229 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 233 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 236 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 238 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 243 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 246 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 251 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 255 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 260 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 263 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 265 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 269 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 270 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 272 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 273 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 274 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 277 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 278 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 281 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 286 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 288 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 290 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 291 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 292 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 295 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 296 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 297 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 299 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 300 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 304 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 305 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 306 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 308 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 309 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 310 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 314 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 318 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 319 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 323 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 328 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 332 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 337 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 339 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 342 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 343 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 346 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 347 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 350 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 352 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 355 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 356 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 357 := forall_lt_chunk a162 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 180) :=
  covered_of_runs (top_valid 180) paths_eq (by decide) (by decide)
    (fun i hi => a163 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part180
