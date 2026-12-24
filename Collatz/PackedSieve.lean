import Collatz.ResidueSieve

/-!
# A lane-packed check for the residue sieve

`Collatz.ResidueSieve` proves `VerifiedBelow B` from a cover of the root class by nodes, each of
which is closed either by a direct test or by a sieve run that follows one integer at a time.
In the kernel a loop iteration costs far more than an operation on a long number, so this file
follows many members of a node at once: lane `i` of one large natural number holds, in `w` bits,
the current iterate of the member that lane follows, and one step of `T₁` is applied to every
lane with six operations on the whole number. A member is finished once its iterate is below its
start (`join_of_lt`).

* `pkf B L f` is the packed number `∑ i < L, f i * B ^ i`.
* `step` applies `T₁` to every lane (`step_pkf`), provided no lane has reached `2 ^ (w - 2)`;
  `steps` applies it `k` times.
* `marks` finds the lanes whose value is below the start of the member they follow, and
  `choose` replaces the value of those lanes.
* `loop` runs `S` groups. A lane follows a block of `C` consecutive members one after the other.
  At the beginning of a group every finished lane moves to its next member; then every lane
  takes `k` steps. A run therefore lasts about as long as the average block of members, not as
  long as its slowest member.
* `check_sound` turns a successful run into joins for a range of members of a node.

`Collatz.PackedCover` covers the root class with such runs. Nothing here changes the sieve of
`Collatz.ResidueSieve`.
-/

namespace Collatz.PackedSieve

open Collatz Collatz.Cycles Collatz.ResidueSieve

/-! ## Packed numbers -/

/-- `∑ i < L, f i * B ^ i`, lowest lane first. -/
def pkf (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, f => f 0 + B * pkf B L (fun i => f (i + 1))

theorem pkf_congr {B L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i = g i) :
    pkf B L f = pkf B L g := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih =>
    simp only [pkf]
    rw [h 0 (Nat.succ_pos L), ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem pkf_add (B L : ℕ) (f g : ℕ → ℕ) :
    pkf B L (fun i => f i + g i) = pkf B L f + pkf B L g := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih =>
    simp only [pkf]
    rw [ih (fun i => f (i + 1)) (fun i => g (i + 1))]
    ring

theorem pkf_mul (B L c : ℕ) (f : ℕ → ℕ) :
    pkf B L (fun i => c * f i) = c * pkf B L f := by
  induction L generalizing f with
  | zero => simp [pkf]
  | succ L ih =>
    simp only [pkf]
    rw [ih (fun i => f (i + 1))]
    ring

theorem pkf_const (B L c : ℕ) : pkf B L (fun _ => c) = pkf B L (fun _ => 1) * c := by
  rw [Nat.mul_comm, ← pkf_mul]
  exact pkf_congr (fun _ _ => (Nat.mul_one c).symm)

theorem pkf_zero (B L : ℕ) : pkf B L (fun _ => 0) = 0 := by
  rw [pkf_const, Nat.mul_zero]

theorem pkf_mono {B L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i ≤ g i) :
    pkf B L f ≤ pkf B L g := by
  induction L generalizing f g with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    simp only [pkf]
    exact Nat.add_le_add (h 0 (Nat.succ_pos L))
      (Nat.mul_le_mul_left B (ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))))

theorem pkf_sub {B L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, g i ≤ f i) :
    pkf B L f - pkf B L g = pkf B L (fun i => f i - g i) := by
  have hadd : pkf B L (fun i => f i - g i) + pkf B L g = pkf B L f := by
    rw [← pkf_add]
    exact pkf_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem pkf_half {B L : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i % 2 = 0) :
    pkf B L f / 2 = pkf B L (fun i => f i / 2) := by
  have h2 : pkf B L f = 2 * pkf B L (fun i => f i / 2) := by
    rw [← pkf_mul]
    exact pkf_congr (fun i hi => by have := h i hi; omega)
  rw [h2]
  exact Nat.mul_div_cancel_left _ (by decide)

theorem pkf_inj {B L : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < L, f i < B) (hg : ∀ i < L, g i < B)
    (h : pkf B L f = pkf B L g) : ∀ i < L, f i = g i := by
  induction L generalizing f g with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ L ih =>
    simp only [pkf] at h
    have hf0 := hf 0 (Nat.succ_pos L)
    have hg0 := hg 0 (Nat.succ_pos L)
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hf0
    have h0 : f 0 = g 0 := by
      have hm := congrArg (fun x => x % B) h
      simp only [Nat.add_mul_mod_self_left] at hm
      rwa [Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hm
    have hrest : pkf B L (fun i => f (i + 1)) = pkf B L (fun i => g (i + 1)) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hg (j + 1) (Nat.succ_lt_succ hj)) hrest i (Nat.lt_of_succ_lt_succ hi)

theorem pkf_split (B L M : ℕ) (f : ℕ → ℕ) :
    pkf B (L + M) f = pkf B L f + B ^ L * pkf B M (fun i => f (L + i)) := by
  induction L generalizing f with
  | zero => simp [pkf]
  | succ L ih =>
    have hLM : L + 1 + M = (L + M) + 1 := by omega
    rw [hLM]
    simp only [pkf]
    rw [ih (fun i => f (i + 1))]
    have hfun : (fun i => f (L + i + 1)) = (fun i => f (L + 1 + i)) := by
      funext i
      congr 1
      omega
    rw [hfun, pow_succ]
    ring

/-! ## Bit operations on packed numbers -/

theorem and_split {w a b x y : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (a + 2 ^ w * x) &&& (b + 2 ^ w * y) = (a &&& b) + 2 ^ w * (x &&& y) := by
  have hmod : ((a + 2 ^ w * x) &&& (b + 2 ^ w * y)) % 2 ^ w = a &&& b := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hdiv : ((a + 2 ^ w * x) &&& (b + 2 ^ w * y)) / 2 ^ w = x &&& y := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      Nat.zero_add, Nat.zero_add]
  have hsum := Nat.mod_add_div ((a + 2 ^ w * x) &&& (b + 2 ^ w * y)) (2 ^ w)
  rw [hmod, hdiv] at hsum
  exact hsum.symm

theorem pkf_and {w L : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < L, f i < 2 ^ w) (hg : ∀ i < L, g i < 2 ^ w) :
    pkf (2 ^ w) L f &&& pkf (2 ^ w) L g = pkf (2 ^ w) L (fun i => f i &&& g i) := by
  induction L generalizing f g with
  | zero => simp [pkf]
  | succ L ih =>
    simp only [pkf]
    rw [and_split (hf 0 (Nat.succ_pos L)) (hg 0 (Nat.succ_pos L)),
      ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hg (i + 1) (Nat.succ_lt_succ hi))]

/-! ## Facts about one lane -/

theorem lane_select {k o x : ℕ} (ho : o ≤ 1) (hx : x < 2 ^ k) :
    x &&& (o * (2 ^ k - 1)) = o * x := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ho with rfl | rfl
  · rw [Nat.zero_mul, Nat.zero_mul, Nat.and_zero]
  · rw [Nat.one_mul, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem T₁_lt_two_pow {k x : ℕ} (hx : x < 2 ^ k) : T₁ x < 2 ^ (k + 1) := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T₁_even h, hp]; omega
  · rw [T₁_odd h, hp]; omega

theorem and_top_bit {k z : ℕ} (hz : z < 2 * 2 ^ k) :
    z &&& 2 ^ k = 2 ^ k * (if 2 ^ k ≤ z then 1 else 0) := by
  have hpos := Nat.two_pow_pos k
  by_cases h : 2 ^ k ≤ z
  · rw [if_pos h, Nat.mul_one]
    have h1 := and_split (w := k) (a := z - 2 ^ k) (b := 0) (x := 1) (y := 1) (by omega) hpos
    rw [Nat.mul_one, Nat.and_zero, Nat.and_self, Nat.zero_add, Nat.mul_one, Nat.zero_add] at h1
    have h2 : z - 2 ^ k + 2 ^ k = z := by omega
    rwa [h2] at h1
  · rw [if_neg h, Nat.mul_zero]
    have h1 := and_split (w := k) (a := z) (b := 0) (x := 0) (y := 1) (by omega) hpos
    rw [Nat.mul_zero, Nat.mul_one, Nat.and_zero, Nat.zero_and, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add, Nat.add_zero] at h1
    exact h1

theorem lane_odd_mask {k y : ℕ} (hy : y < 2 ^ k) : y &&& (2 ^ k - y % 2) = y % 2 * y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h, Nat.sub_zero, Nat.zero_mul, and_top_bit (by omega), if_neg (by omega), Nat.mul_zero]
  · rw [h, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]

theorem lane_T₁ (y : ℕ) : (y + y % 2) / 2 + y % 2 * y = T₁ y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [T₁_even h, h]; omega
  · rw [T₁_odd h, h]; omega

theorem iterate_T₁_lt {m : ℕ} : ∀ (k y : ℕ), y < 2 ^ m → T₁^[k] y < 2 ^ (m + k)
  | 0, _, h => h
  | k + 1, y, h => by
    have h1 := iterate_T₁_lt k (T₁ y) (T₁_lt_two_pow h)
    have e : m + 1 + k = m + (k + 1) := by omega
    rw [e] at h1
    exact h1

/-- A number below `2 ^ w` with none of its bits `m, …, w - 1` is below `2 ^ m`. -/
theorem lt_of_and_high {w m x : ℕ} (hm : m ≤ w) (hx : x < 2 ^ w)
    (h : x &&& (2 ^ w - 2 ^ m) = 0) : x < 2 ^ m := by
  have hpm := Nat.two_pow_pos m
  have hw : 2 ^ w = 2 ^ m * 2 ^ (w - m) := by
    rw [← pow_add]
    congr 1
    omega
  have hc : 2 ^ w - 2 ^ m = 0 + 2 ^ m * (2 ^ (w - m) - 1) := by
    rw [Nat.zero_add, Nat.mul_sub_one, ← hw]
  have hdiv : x / 2 ^ m < 2 ^ (w - m) := by
    rw [Nat.div_lt_iff_lt_mul hpm, Nat.mul_comm, ← hw]
    exact hx
  have hsplit : x % 2 ^ m + 2 ^ m * (x / 2 ^ m) = x := Nat.mod_add_div x (2 ^ m)
  have h2 : (x % 2 ^ m + 2 ^ m * (x / 2 ^ m)) &&& (0 + 2 ^ m * (2 ^ (w - m) - 1)) = 0 := by
    rw [hsplit, ← hc]
    exact h
  rw [and_split (Nat.mod_lt _ hpm) hpm, Nat.and_zero, Nat.zero_add,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv] at h2
  rcases Nat.lt_or_ge x (2 ^ m) with hlt | hge
  · exact hlt
  · have h3 := Nat.div_pos hge hpm
    rcases Nat.mul_eq_zero.mp h2 with h4 | h4
    · omega
    · omega

/-! ## Lanes `0, 1, …, 2 ^ e - 1` -/

/-- `∑ i < 2 ^ e, B ^ i`. -/
def onesPow (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => onesPow B e * (1 + B ^ 2 ^ e)

/-- `∑ i < 2 ^ e, i * B ^ i`. -/
def rampPow (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => rampPow B e + B ^ 2 ^ e * (rampPow B e + 2 ^ e * onesPow B e)

theorem onesPow_eq (B e : ℕ) : onesPow B e = pkf B (2 ^ e) (fun _ => 1) := by
  induction e with
  | zero => simp [onesPow, pkf]
  | succ e ih =>
    have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; ring
    rw [h2, pkf_split, onesPow, ih]
    ring

theorem rampPow_eq (B e : ℕ) : rampPow B e = pkf B (2 ^ e) (fun i => i) := by
  induction e with
  | zero => simp [rampPow, pkf]
  | succ e ih =>
    have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; ring
    have hshift : pkf B (2 ^ e) (fun i => 2 ^ e + i) =
        2 ^ e * pkf B (2 ^ e) (fun _ => 1) + pkf B (2 ^ e) (fun i => i) := by
      rw [← pkf_mul, ← pkf_add]
      exact pkf_congr (fun i _ => by ring)
    rw [h2, pkf_split, rampPow, ih, onesPow_eq, hshift]
    ring

/-! ## One step of `T₁` on every lane -/

/-- One step of `T₁` on every lane of `Y`, computed as `(y + o) / 2 + o * y` with `o` the parity
of `y`. `ONES` has a one in each lane and `H` has bit `w - 1` of each lane. The kernel's own
operations on natural numbers are written out; `step_eq` gives the usual notation. -/
def step (ONES H Y : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.add Y (Nat.land Y ONES)) 1)
    (Nat.land Y (Nat.sub H (Nat.land Y ONES)))

theorem step_eq (ONES H Y : ℕ) :
    step ONES H Y = ((Y + (Y &&& ONES)) >>> 1) + (Y &&& (H - (Y &&& ONES))) := rfl

theorem step_pkf {w L : ℕ} (hw : 2 ≤ w) {y : ℕ → ℕ} (hy : ∀ i < L, y i < 2 ^ (w - 2)) :
    step (pkf (2 ^ w) L (fun _ => 1)) (pkf (2 ^ w) L (fun _ => 2 ^ (w - 1)))
        (pkf (2 ^ w) L y) = pkf (2 ^ w) L (fun i => T₁ (y i)) := by
  have hyw : ∀ i < L, y i < 2 ^ w := fun i hi =>
    Nat.lt_of_lt_of_le (hy i hi) (Nat.pow_le_pow_right (by decide) (by omega))
  have hy1 : ∀ i < L, y i < 2 ^ (w - 1) := fun i hi =>
    Nat.lt_of_lt_of_le (hy i hi) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1w : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hPw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (w - 1)
  have hO : pkf (2 ^ w) L y &&& pkf (2 ^ w) L (fun _ => 1) =
      pkf (2 ^ w) L (fun i => y i % 2) := by
    rw [pkf_and hyw (fun _ _ => h1w)]
    exact pkf_congr (fun i _ => Nat.and_one_is_mod (y i))
  have hM : pkf (2 ^ w) L (fun _ => 2 ^ (w - 1)) - pkf (2 ^ w) L (fun i => y i % 2) =
      pkf (2 ^ w) L (fun i => 2 ^ (w - 1) - y i % 2) :=
    pkf_sub (fun i _ => by omega)
  have hsel : pkf (2 ^ w) L y &&& pkf (2 ^ w) L (fun i => 2 ^ (w - 1) - y i % 2) =
      pkf (2 ^ w) L (fun i => y i % 2 * y i) := by
    rw [pkf_and hyw (fun i _ => by omega)]
    exact pkf_congr (fun i hi => lane_odd_mask (hy1 i hi))
  rw [step_eq, hO, hM, hsel, ← pkf_add, Nat.shiftRight_eq_div_pow, pow_one,
    pkf_half (fun i _ => by omega), ← pkf_add]
  exact pkf_congr (fun i _ => lane_T₁ (y i))

/-- `k` steps of `T₁` on every lane. -/
def steps (ONES H : ℕ) : ℕ → ℕ → ℕ
  | 0, Y => Y
  | k + 1, Y => steps ONES H k (step ONES H Y)

theorem steps_pkf {w L : ℕ} (hw : 2 ≤ w) : ∀ (k : ℕ) (y : ℕ → ℕ), k + 1 ≤ w →
    (∀ i < L, y i < 2 ^ (w - 1 - k)) →
    steps (pkf (2 ^ w) L (fun _ => 1)) (pkf (2 ^ w) L (fun _ => 2 ^ (w - 1))) k
        (pkf (2 ^ w) L y) = pkf (2 ^ w) L (fun i => T₁^[k] (y i))
  | 0, _, _, _ => rfl
  | k + 1, y, hk, hy => by
    have hy2 : ∀ i < L, y i < 2 ^ (w - 2) := fun i hi =>
      Nat.lt_of_lt_of_le (hy i hi) (Nat.pow_le_pow_right (by decide) (by omega))
    have hT : ∀ i < L, T₁ (y i) < 2 ^ (w - 1 - k) := fun i hi => by
      have h1 := T₁_lt_two_pow (hy i hi)
      have e : w - 1 - (k + 1) + 1 = w - 1 - k := by omega
      rwa [e] at h1
    show steps _ _ k (step _ _ (pkf (2 ^ w) L y)) = _
    rw [step_pkf hw hy2, steps_pkf hw k (fun i => T₁ (y i)) (by omega) hT]
    exact pkf_congr (fun i _ => (Function.iterate_succ_apply T₁ k (y i)).symm)

/-! ## Which lanes are done, and the choice between two packed numbers -/

/-- A one in the lowest bit of every lane of `X` whose value is below the start of that lane;
`NH` holds the starts plus `2 ^ w1 - 1`, and `H` has bit `w1` of every lane. -/
def marks (w1 H NH X : ℕ) : ℕ := Nat.shiftRight (Nat.land (Nat.sub NH X) H) w1

theorem marks_eq (w1 H NH X : ℕ) : marks w1 H NH X = ((NH - X) &&& H) >>> w1 := rfl

theorem marks_pkf {w L : ℕ} (hw : 2 ≤ w) {n x : ℕ → ℕ} (hn : ∀ i < L, n i < 2 ^ (w - 1))
    (hx : ∀ i < L, x i < 2 ^ (w - 1)) :
    marks (w - 1) (pkf (2 ^ w) L (fun _ => 2 ^ (w - 1)))
        (pkf (2 ^ w) L (fun i => n i + (2 ^ (w - 1) - 1))) (pkf (2 ^ w) L x) =
      pkf (2 ^ w) L (fun i => if x i < n i then 1 else 0) := by
  have hpw : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hw1 : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hw1, pow_succ]
    ring
  have hpos := Nat.two_pow_pos (w - 1)
  rw [marks_eq, pkf_sub (fun i hi => by have := hx i hi; omega),
    pkf_and (fun i hi => by have := hn i hi; omega) (fun _ _ => by omega)]
  have hdig : ∀ i < L, (n i + (2 ^ (w - 1) - 1) - x i) &&& 2 ^ (w - 1) =
      2 ^ (w - 1) * (if x i < n i then 1 else 0) := by
    intro i hi
    have h1 := hn i hi
    have h2 := hx i hi
    rw [and_top_bit (by omega)]
    by_cases hlt : x i < n i
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
  rw [pkf_congr hdig, pkf_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hpos]

/-- The lanes of `XS` where `MASK` is full and the lanes of `X` where it is zero. -/
def choose (X XS MASK : ℕ) : ℕ := Nat.add (Nat.sub X (Nat.land X MASK)) (Nat.land XS MASK)

theorem choose_eq (X XS MASK : ℕ) : choose X XS MASK = X - (X &&& MASK) + (XS &&& MASK) := rfl

theorem choose_pkf {w L : ℕ} {f x xs : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (hx : ∀ i < L, x i < 2 ^ w)
    (hxs : ∀ i < L, xs i < 2 ^ w) :
    choose (pkf (2 ^ w) L x) (pkf (2 ^ w) L xs) (pkf (2 ^ w) L f * (2 ^ w - 1)) =
      pkf (2 ^ w) L (fun i => x i - f i * x i + f i * xs i) := by
  have hpos := Nat.two_pow_pos w
  have hmask : pkf (2 ^ w) L f * (2 ^ w - 1) = pkf (2 ^ w) L (fun i => f i * (2 ^ w - 1)) := by
    rw [Nat.mul_comm, ← pkf_mul]
    exact pkf_congr (fun i _ => Nat.mul_comm _ _)
  have hmlt : ∀ i < L, f i * (2 ^ w - 1) < 2 ^ w := fun i _ => by
    have := Nat.mul_le_mul_right (2 ^ w - 1) (hf i)
    omega
  have hsel1 : pkf (2 ^ w) L x &&& pkf (2 ^ w) L (fun i => f i * (2 ^ w - 1)) =
      pkf (2 ^ w) L (fun i => f i * x i) := by
    rw [pkf_and hx hmlt]
    exact pkf_congr (fun i hi => lane_select (hf i) (hx i hi))
  have hsel2 : pkf (2 ^ w) L xs &&& pkf (2 ^ w) L (fun i => f i * (2 ^ w - 1)) =
      pkf (2 ^ w) L (fun i => f i * xs i) := by
    rw [pkf_and hxs hmlt]
    exact pkf_congr (fun i hi => lane_select (hf i) (hxs i hi))
  rw [choose_eq, hmask, hsel1, hsel2, pkf_sub (fun i _ => by
      have := Nat.mul_le_mul_right (x i) (hf i)
      omega), ← pkf_add]

/-- If no lane of a packed number has one of its bits `m, …, w - 1`, every lane is below
`2 ^ m`. -/
theorem top_clear {w L m : ℕ} (hm : m ≤ w) {y : ℕ → ℕ} (hyw : ∀ i < L, y i < 2 ^ w)
    (h : Nat.beq (pkf (2 ^ w) L y &&& pkf (2 ^ w) L (fun _ => 2 ^ w - 2 ^ m)) 0 = true) :
    ∀ i < L, y i < 2 ^ m := by
  have hpos := Nat.two_pow_pos w
  have hpm := Nat.two_pow_pos m
  have h0 := Nat.eq_of_beq_eq_true h
  rw [pkf_and hyw (fun _ _ => by omega), ← pkf_zero (2 ^ w) L] at h0
  intro i hi
  have hd := pkf_inj (fun j hj => Nat.lt_of_le_of_lt Nat.and_le_left (hyw j hj))
    (fun _ _ => hpos) h0 i hi
  exact lt_of_and_high hm (hyw i hi) hd

/-! ## The run -/

/-- Run `S` groups. At the beginning of a group, a lane whose value is below the start of the
member it follows moves to the next member of its block: its start grows by `dN` and its value
becomes the image of that member, which is `dX` more than the image of the one before. Then no
lane may have one of its top `k + 1` bits, and every lane takes `k` steps of `T₁`. At the end
every start must be above the corresponding lane of `TM`. -/
def loop (w1 k ONES FULL TOPK H dN dX TM : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, NH, _ => Nat.beq (marks w1 H NH TM) ONES
  | S + 1, X, NH, XS =>
    let F := marks w1 H NH X
    let XS' := Nat.add XS (Nat.mul F dX)
    let Y := choose X XS' (Nat.mul F FULL)
    and (Nat.beq (Nat.land Y TOPK) 0)
      (loop w1 k ONES FULL TOPK H dN dX TM S (steps ONES H k Y) (Nat.add NH (Nat.mul F dN)) XS')

theorem loop_zero (w1 k ONES FULL TOPK H dN dX TM X NH XS : ℕ) :
    loop w1 k ONES FULL TOPK H dN dX TM 0 X NH XS = Nat.beq (marks w1 H NH TM) ONES := rfl

theorem loop_succ (w1 k ONES FULL TOPK H dN dX TM S X NH XS : ℕ) :
    loop w1 k ONES FULL TOPK H dN dX TM (S + 1) X NH XS =
      (Nat.beq (choose X (XS + marks w1 H NH X * dX) (marks w1 H NH X * FULL) &&& TOPK) 0 &&
        loop w1 k ONES FULL TOPK H dN dX TM S
          (steps ONES H k (choose X (XS + marks w1 H NH X * dX) (marks w1 H NH X * FULL)))
          (NH + marks w1 H NH X * dN) (XS + marks w1 H NH X * dX)) := rfl

/-- What a lane knows: it follows member `q0 + i * C + cnt` of the node, holds an iterate of
its image, and every earlier member of its block joins a smaller start. -/
def LaneInv (s : Node) (q0 C i x n xs cnt : ℕ) : Prop :=
  n = s.r + s.two_d * (q0 + i * C + cnt) ∧ xs = s.tr + s.p3 * (q0 + i * C + cnt) ∧
    (∃ τ, x = T₁^[τ] xs) ∧ ∀ c < cnt, HasSmallerJoin (s.r + s.two_d * (q0 + i * C + c))

theorem loop_sound {w L k C q0 Smax : ℕ} {s : Node} (hk : k + 2 ≤ w) (hv : s.Valid)
    (htd : 0 < s.two_d)
    (hN : s.r + s.two_d * (q0 + L * C + Smax) < 2 ^ (w - 2))
    (hX : s.tr + s.p3 * (q0 + L * C + Smax + 1) < 2 ^ (w - 2)) :
    ∀ (S : ℕ) (x n xs cnt : ℕ → ℕ),
      (∀ i < L, LaneInv s q0 C i (x i) (n i) (xs i) (cnt i)) →
      (∀ i < L, cnt i + S ≤ Smax) → (∀ i < L, x i < 2 ^ (w - 1)) →
      loop (w - 1) k (pkf (2 ^ w) L (fun _ => 1)) (2 ^ w - 1)
        (pkf (2 ^ w) L (fun _ => 2 ^ w - 2 ^ (w - 1 - k)))
        (pkf (2 ^ w) L (fun _ => 2 ^ (w - 1))) s.two_d s.p3
        (pkf (2 ^ w) L (fun i => s.r + s.two_d * (q0 + i * C + C) - 1)) S
        (pkf (2 ^ w) L x) (pkf (2 ^ w) L (fun i => n i + (2 ^ (w - 1) - 1)))
        (pkf (2 ^ w) L xs) = true →
      ∀ i < L, ∀ c < C, HasSmallerJoin (s.r + s.two_d * (q0 + i * C + c)) := by
  have hw : 2 ≤ w := by omega
  obtain ⟨hr, _, d, hd⟩ := hv
  have hPw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h21 : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1w : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  -- bounds that hold for any lane that can still count `S` more
  have hbound : ∀ (i cnt S : ℕ), i < L → cnt + S ≤ Smax →
      s.r + s.two_d * (q0 + i * C + cnt) < 2 ^ (w - 2) ∧
      s.tr + s.p3 * (q0 + i * C + cnt + 1) < 2 ^ (w - 2) ∧
      s.r + s.two_d * (q0 + i * C + C) < 2 ^ (w - 2) := by
    intro i cnt S hi hc
    have hiC : i * C + C ≤ L * C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hi)
      rwa [Nat.succ_mul] at this
    have h1 : q0 + i * C + cnt ≤ q0 + L * C + Smax := by omega
    have h2 := Nat.mul_le_mul_left s.two_d h1
    have h3 : q0 + i * C + cnt + 1 ≤ q0 + L * C + Smax + 1 := by omega
    have h4 := Nat.mul_le_mul_left s.p3 h3
    have h5 : q0 + i * C + C ≤ q0 + L * C + Smax := by omega
    have h6 := Nat.mul_le_mul_left s.two_d h5
    refine ⟨?_, ?_, ?_⟩ <;> omega
  intro S
  induction S with
  | zero =>
    intro x n xs cnt hinv hcnt _ h
    rw [loop_zero] at h
    have hn : ∀ i < L, n i < 2 ^ (w - 1) := fun i hi => by
      rw [(hinv i hi).1]
      have := (hbound i (cnt i) 0 hi (hcnt i hi)).1
      omega
    have ht : ∀ i < L, s.r + s.two_d * (q0 + i * C + C) - 1 < 2 ^ (w - 1) := fun i hi => by
      have := (hbound i (cnt i) 0 hi (hcnt i hi)).2.2
      omega
    have h0 := Nat.eq_of_beq_eq_true h
    rw [marks_pkf hw hn ht] at h0
    intro i hi c hc
    have hdig := pkf_inj (fun j _ => by split <;> omega) (fun _ _ => h1w) h0 i hi
    have hlt : s.r + s.two_d * (q0 + i * C + C) - 1 < n i := by
      by_contra hne
      rw [if_neg hne] at hdig
      exact absurd hdig (by decide)
    rw [(hinv i hi).1] at hlt
    have hle : s.two_d * (q0 + i * C + C) ≤ s.two_d * (q0 + i * C + cnt i) := by omega
    have hC : q0 + i * C + C ≤ q0 + i * C + cnt i := Nat.le_of_mul_le_mul_left hle htd
    exact (hinv i hi).2.2.2 c (by omega)
  | succ S ih =>
    intro x n xs cnt hinv hcnt hxw h
    rw [loop_succ, Bool.and_eq_true] at h
    obtain ⟨htop, hrest⟩ := h
    have hn : ∀ i < L, n i < 2 ^ (w - 1) := fun i hi => by
      rw [(hinv i hi).1]
      have := (hbound i (cnt i) (S + 1) hi (hcnt i hi)).1
      omega
    have hxs : ∀ i < L, xs i + s.p3 < 2 ^ (w - 2) := fun i hi => by
      rw [(hinv i hi).2.1]
      have h1 := (hbound i (cnt i) (S + 1) hi (hcnt i hi)).2.1
      have h2 : s.tr + s.p3 * (q0 + i * C + cnt i + 1) =
          s.tr + s.p3 * (q0 + i * C + cnt i) + s.p3 := by ring
      omega
    have hf1 : ∀ i, (if x i < n i then 1 else 0) ≤ 1 := fun i => by split <;> omega
    have hxw' : ∀ i < L, x i < 2 ^ w := fun i hi => Nat.lt_trans (hxw i hi) hPw
    have hxsw : ∀ i < L, xs i + (if x i < n i then 1 else 0) * s.p3 < 2 ^ w := fun i hi => by
      have h1 := hxs i hi
      have h2 := Nat.mul_le_mul_right s.p3 (hf1 i)
      omega
    have hF := marks_pkf hw hn hxw
    have hNH : pkf (2 ^ w) L (fun i => n i + (2 ^ (w - 1) - 1)) +
        pkf (2 ^ w) L (fun i => if x i < n i then 1 else 0) * s.two_d =
        pkf (2 ^ w) L (fun i => (n i + (if x i < n i then 1 else 0) * s.two_d) +
          (2 ^ (w - 1) - 1)) := by
      rw [Nat.mul_comm, ← pkf_mul, ← pkf_add]
      exact pkf_congr (fun i _ => by ring)
    have hXS : pkf (2 ^ w) L xs + pkf (2 ^ w) L (fun i => if x i < n i then 1 else 0) * s.p3 =
        pkf (2 ^ w) L (fun i => xs i + (if x i < n i then 1 else 0) * s.p3) := by
      rw [Nat.mul_comm, ← pkf_mul, ← pkf_add]
      exact pkf_congr (fun i _ => by ring)
    have hY : choose (pkf (2 ^ w) L x)
        (pkf (2 ^ w) L (fun i => xs i + (if x i < n i then 1 else 0) * s.p3))
        (pkf (2 ^ w) L (fun i => if x i < n i then 1 else 0) * (2 ^ w - 1)) =
        pkf (2 ^ w) L (fun i => if x i < n i then xs i + s.p3 else x i) := by
      rw [choose_pkf hf1 hxw' hxsw]
      exact pkf_congr (fun i _ => by
        by_cases hlt : x i < n i
        · simp only [if_pos hlt, Nat.one_mul, Nat.sub_self, Nat.zero_add]
        · simp only [if_neg hlt, Nat.zero_mul, Nat.sub_zero, Nat.add_zero])
    rw [hF, hXS, hY] at htop hrest
    rw [hNH] at hrest
    have hyw : ∀ i < L, (if x i < n i then xs i + s.p3 else x i) < 2 ^ w := fun i hi => by
      have h1 := hxs i hi
      have h2 := hxw' i hi
      split <;> omega
    have hyK := top_clear (m := w - 1 - k) (by omega) hyw htop
    rw [steps_pkf hw k _ (by omega) hyK] at hrest
    refine ih (fun i => T₁^[k] (if x i < n i then xs i + s.p3 else x i))
      (fun i => n i + (if x i < n i then 1 else 0) * s.two_d)
      (fun i => xs i + (if x i < n i then 1 else 0) * s.p3)
      (fun i => cnt i + (if x i < n i then 1 else 0)) ?_ ?_ ?_ hrest
    · intro i hi
      obtain ⟨hn', hxs', ⟨τ, hτ⟩, hjoin⟩ := hinv i hi
      by_cases hlt : x i < n i
      · simp only [if_pos hlt, Nat.one_mul]
        refine ⟨?_, ?_, ⟨k, rfl⟩, ?_⟩
        · rw [hn']; ring
        · rw [hxs']; ring
        · intro c hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
          · exact hjoin c hc'
          · refine join_of_lt (k := τ + d) (by omega) ?_
            rw [Function.iterate_add_apply, hd, ← hxs', ← hτ, ← hn']
            exact hlt
      · simp only [if_neg hlt, Nat.zero_mul, Nat.add_zero]
        exact ⟨hn', hxs', ⟨k + τ, by rw [Function.iterate_add_apply, hτ]⟩, hjoin⟩
    · intro i hi
      have := hcnt i hi
      by_cases hlt : x i < n i
      · simp only [if_pos hlt]; omega
      · simp only [if_neg hlt]; omega
    · intro i hi
      have h1 := iterate_T₁_lt k _ (hyK i hi)
      have e : w - 1 - k + k = w - 1 := by omega
      rwa [e] at h1

/-! ## The check for one range of members of a node -/

/-- The members `r + twoD * q`, `q0 ≤ q < q0 + 2 ^ el * C`, of a node with image `tr + p3 * q`:
`2 ^ el` lanes of `w` bits, each following `C` consecutive members, for `S` groups of `k`
steps. -/
def check (w el k C S r twoD tr p3 q0 : ℕ) : Bool :=
  decide (k + 2 ≤ w) && decide (0 < twoD) &&
    decide (r + twoD * (q0 + 2 ^ el * C + S) < 2 ^ (w - 2)) &&
    decide (tr + p3 * (q0 + 2 ^ el * C + S + 1) < 2 ^ (w - 2)) &&
    loop (w - 1) k (onesPow (2 ^ w) el) (2 ^ w - 1)
      (onesPow (2 ^ w) el * (2 ^ w - 2 ^ (w - 1 - k)))
      (onesPow (2 ^ w) el * 2 ^ (w - 1)) twoD p3
      ((r + twoD * (q0 + C) - 1) * onesPow (2 ^ w) el + twoD * C * rampPow (2 ^ w) el) S
      ((tr + p3 * q0) * onesPow (2 ^ w) el + p3 * C * rampPow (2 ^ w) el)
      ((r + twoD * q0) * onesPow (2 ^ w) el + twoD * C * rampPow (2 ^ w) el +
        onesPow (2 ^ w) el * (2 ^ (w - 1) - 1))
      ((tr + p3 * q0) * onesPow (2 ^ w) el + p3 * C * rampPow (2 ^ w) el)

theorem check_sound {w el k C S q0 : ℕ} {s : Node} (hv : s.Valid)
    (h : check w el k C S s.r s.two_d s.tr s.p3 q0 = true) :
    ∀ q, q0 ≤ q → q < q0 + 2 ^ el * C → HasSmallerJoin (s.r + s.two_d * q) := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, htd⟩, hN⟩, hX⟩, hloop⟩ := h
  have hr := hv.1
  have hX0 : (s.tr + s.p3 * q0) * onesPow (2 ^ w) el + s.p3 * C * rampPow (2 ^ w) el =
      pkf (2 ^ w) (2 ^ el) (fun i => s.tr + s.p3 * (q0 + i * C)) := by
    rw [onesPow_eq, rampPow_eq, ← pkf_mul, ← pkf_mul, ← pkf_add]
    exact pkf_congr (fun i _ => by ring)
  have hNH0 : (s.r + s.two_d * q0) * onesPow (2 ^ w) el + s.two_d * C * rampPow (2 ^ w) el +
      onesPow (2 ^ w) el * (2 ^ (w - 1) - 1) =
      pkf (2 ^ w) (2 ^ el) (fun i => s.r + s.two_d * (q0 + i * C) + (2 ^ (w - 1) - 1)) := by
    rw [onesPow_eq, rampPow_eq, ← pkf_const, ← pkf_mul, ← pkf_mul, ← pkf_add, ← pkf_add]
    exact pkf_congr (fun i _ => by ring)
  have hT : onesPow (2 ^ w) el * (2 ^ w - 2 ^ (w - 1 - k)) =
      pkf (2 ^ w) (2 ^ el) (fun _ => 2 ^ w - 2 ^ (w - 1 - k)) := by
    rw [onesPow_eq, ← pkf_const]
  have hH : onesPow (2 ^ w) el * 2 ^ (w - 1) = pkf (2 ^ w) (2 ^ el) (fun _ => 2 ^ (w - 1)) := by
    rw [onesPow_eq, ← pkf_const]
  have hTM : (s.r + s.two_d * (q0 + C) - 1) * onesPow (2 ^ w) el +
      s.two_d * C * rampPow (2 ^ w) el =
      pkf (2 ^ w) (2 ^ el) (fun i => s.r + s.two_d * (q0 + i * C + C) - 1) := by
    rw [onesPow_eq, rampPow_eq, ← pkf_mul, ← pkf_mul, ← pkf_add]
    exact pkf_congr (fun i _ => by
      have key : s.r + s.two_d * (q0 + i * C + C) =
          s.r + s.two_d * (q0 + C) + s.two_d * C * i := by ring
      rw [key]
      omega)
  rw [hX0, hNH0, hT, hH, hTM, onesPow_eq] at hloop
  have hres := loop_sound (L := 2 ^ el) (C := C) (q0 := q0) (Smax := S) hk hv htd hN hX S
    (fun i => s.tr + s.p3 * (q0 + i * C)) (fun i => s.r + s.two_d * (q0 + i * C))
    (fun i => s.tr + s.p3 * (q0 + i * C)) (fun _ => 0)
    (fun i _ => ⟨rfl, rfl, ⟨0, rfl⟩, fun c hc => absurd hc (Nat.not_lt_zero c)⟩)
    (fun _ _ => by omega)
    (fun i hi => by
      have hiC : i * C ≤ 2 ^ el * C := Nat.mul_le_mul_right C (Nat.le_of_lt hi)
      have h1 : q0 + i * C ≤ q0 + 2 ^ el * C + S + 1 := by omega
      have h2 := Nat.mul_le_mul_left s.p3 h1
      have h3 : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    hloop
  intro q hq0 hq
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · rw [hC0, Nat.mul_zero, Nat.add_zero] at hq
    omega
  · have hi : (q - q0) / C < 2 ^ el := by
      rw [Nat.div_lt_iff_lt_mul hCpos]
      omega
    have hc : (q - q0) % C < C := Nat.mod_lt _ hCpos
    have hjoin := hres ((q - q0) / C) hi ((q - q0) % C) hc
    have hq' : q0 + (q - q0) / C * C + (q - q0) % C = q := by
      have := Nat.div_add_mod (q - q0) C
      rw [Nat.mul_comm] at this
      omega
    rwa [hq'] at hjoin

end Collatz.PackedSieve
