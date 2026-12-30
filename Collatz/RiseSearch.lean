import Collatz.FourRise.Lookup
import Collatz.FourRise.Replay
import Collatz.PackedSieve
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A search that bounds many consecutive rises

`steps r n` (namespace `Collatz.FourRise`) is the number of odd steps of the shortcut map in the first `r`
rises of an odd `n`; a rise is a maximal run of odd steps and is followed by halvings down to the next odd
number, the next valley. This file gives a checker, to be evaluated by the kernel, and its soundness:
`cap_of_node` turns a passed check into `steps r x ≤ T - 1` for every odd `x < 2 ^ N`.

For a start `x` write `m = x + 1`. After some complete blocks (a rise and its fall) with `s` odd steps and
total length `L` there is a number `Q` with `3 ^ s * m + Q = 2 ^ L * (valley + 1)` (`Inv`). The search runs
over these prefixes for `r - 2` blocks, as long as `L ≤ N`:

* the starts whose next rise or fall would pass bit `N` reduce to one candidate, which is replayed
  (`rise_overflow`, `fall_overflow`, `candOK`);
* a prefix of `r - 2` blocks fixes `m` modulo `2 ^ L`, and the last two rises can complete `T` odd steps only
  if the quotient of `m` by `2 ^ L` is the offset of the prefix plus the key of a tail, modulo a power of two
  (`key_exists`). The keys of the tails for each `s` are packed in lanes of one natural number, and one
  lane-wise comparison shows that no key lies in the window of the prefix (`lanes_sound`, on the lane lemmas
  of `Collatz.PackedSieve`); a lane that does lie in the window gives a candidate, which is replayed.

The tables of packed keys are data: `tabCheck` compares them in the kernel with `tailKeys`.
`node_of_cells` and `cell_split` cut one search into regions that are checked separately.

Signed: Linh's Claude agent.
-/
namespace Collatz.RiseSearch
open Collatz.FourRise

/-- `(-x) mod 2^e`. -/
def negMod (x e : Nat) : Nat :=
  Nat.land (Nat.sub (Nat.shiftLeft 1 e) (Nat.land x (Nat.sub (Nat.shiftLeft 1 e) 1)))
    (Nat.sub (Nat.shiftLeft 1 e) 1)

/-- A candidate `c` for `n + 1` passes unless it is an even number from 2 to `2^N` whose start has `T` or more
odd steps in `r` rises. -/
def candOK (r N T c : Nat) : Bool :=
  Nat.beq c 0 || (Nat.beq (Nat.land c 1) 1 || (!(Nat.ble c (Nat.shiftLeft 1 N)) ||
    replay (Nat.sub r 1) (Nat.sub T 1) (Nat.sub c 1)))

/-- A bound for a valley plus one after `i` blocks with `s` odd steps. -/
def mmax (N i s : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul (Nat.pow 3 s) (Nat.add (Nat.shiftLeft 1 (Nat.sub N i)) 2)) (Nat.shiftLeft 1 s)) 1

/-- The number of bits of the keys for `s` odd steps in the prefix. -/
def mu (N T s : Nat) : Nat := bif Nat.ble (Nat.add N 1) (Nat.sub T s) then Nat.add N 1 else Nat.sub T s

/-- The residue of `n + 1` modulo `2^L` for a prefix with constant `Q`; `Js` is the inverse of `3^s`. -/
def lowPart (Js L Q : Nat) : Nat := negMod (Nat.mul Q Js) L

/-- The offset of the window of a prefix: `t = offs + key (mod 2^m)` for the quotient `t` of `n + 1` by `2^L`. -/
def offs (m T3 Js L Q : Nat) : Nat :=
  negMod (Nat.mul (Nat.shiftRight (Nat.add (Nat.mul T3 (lowPart Js L Q)) Q) L) Js) m

/-- The slow path of a leaf: every lane in turn. -/
def slowLanes (r N T W m V c0 a L : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    valB (Nat.land (Nat.add a (Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1)))
        (Nat.sub (Nat.shiftLeft 1 m) 1)) (fun t =>
      !(Nat.ble t (Nat.shiftLeft 1 (Nat.sub N L))) || candOK r N T (Nat.add c0 (Nat.shiftLeft t L)))
    && slowLanes r N T W m V c0 a L j

/-- A prefix of `r - 2` blocks: `s` odd steps (`T3 = 3^s`, `Js` its inverse), length `L`, constant `Q`.
One lane-wise comparison shows that no key lies in the window; otherwise every lane is examined. -/
def leaf (r N T W m n V R MR GR T3 Js L Q : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add V (Nat.mul (offs m T3 Js L Q) R)) MR)
      (Nat.mul (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub N L))) 1) R)) GR) GR
  || slowLanes r N T W m V (lowPart Js L Q) (offs m T3 Js L Q) L n

/-- The candidate when a fall passes bit `N`: `((2^L1 - Q3) * Js) mod 2^(N+1)`. -/
def fallCand (N L1 Q3 Js : Nat) : Nat :=
  Nat.land (Nat.mul (Nat.add (Nat.shiftLeft 1 L1) (negMod Q3 (Nat.add N 1))) Js)
    (Nat.sub (Nat.shiftLeft 1 (Nat.add N 1)) 1)

/-- The constant of the prefix after a block with rise `k` and fall `l0 + 1` (`Q3 = 3^k * Q`, `L1 = L + k`). -/
def nextQ (Q3 L1 l0 : Nat) : Nat := Nat.add Q3 (Nat.mul (Nat.shiftLeft 1 L1) (Nat.sub (Nat.shiftLeft 2 l0) 1))

/-- The bound for the next valley plus one (`M3 = 3^k * M`). -/
def nextM (M3 k l0 : Nat) : Nat := Nat.add (Nat.shiftRight M3 (Nat.add (Nat.add k l0) 1)) 1

/-- A fall of `l0 + 1` after a rise of `k` is possible below the bound. -/
def posOK (k l0 M3 : Nat) : Bool := Nat.ble (Nat.shiftLeft 1 (Nat.add (Nat.add k l0) 1)) M3

/-- A one in each of `n` lanes of `W` bits. -/
def repR (n W : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1)

def maskR (m R : Nat) : Nat := Nat.mul (Nat.sub (Nat.shiftLeft 1 m) 1) R

def guardR (R W : Nat) : Nat := Nat.shiftLeft R (Nat.sub W 1)

/-- `J^s mod 2^Pw`. -/
def invMod (J s Pw : Nat) : Nat := Nat.land (Nat.pow J s) (Nat.sub (Nat.shiftLeft 1 Pw) 1)

def tabCount (X : Nat) : Nat := Nat.land X 4294967295

def tabLanes (X : Nat) : Nat := Nat.shiftRight X 32

/-- The largest rise treated exactly at a node: `min (T - s - 1) (N - L)`. -/
def riseMax (N T s L : Nat) : Nat :=
  bif Nat.ble (Nat.sub (Nat.sub T s) 1) (Nat.sub N L) then Nat.sub (Nat.sub T s) 1 else Nat.sub N L

/-- The last block of the prefix, after its rise of `k` odd steps. -/
def lastBlock (r N T i W Pw J : Nat) (tab : Nat → Nat) (s L Q M k : Nat) : Bool :=
  valB (Nat.add s k) fun s1 =>
  valB (Nat.add L k) fun L1 =>
  valB (Nat.mul (Nat.pow 3 k) Q) fun Q3 =>
  valB (Nat.mul (Nat.pow 3 k) M) fun M3 =>
  valB (invMod J s1 Pw) fun Js =>
  candOK r N T (fallCand N L1 Q3 Js) &&
  valB (mu N T s1) fun m =>
  valB (tab s1) fun X =>
  valB (tabCount X) fun n =>
  valB (tabLanes X) fun V =>
  valB (repR n W) fun R =>
  valB (maskR m R) fun MR =>
  valB (guardR R W) fun GR =>
  valB (mmax N i s1) fun MX =>
  valB (Nat.pow 3 s1) fun T3 =>
  every (fun l0 =>
    !(posOK k l0 M3) ||
    (Nat.ble (nextM M3 k l0) MX &&
     leaf r N T W m n V R MR GR T3 Js (Nat.add (Nat.add L1 l0) 1) (nextQ Q3 L1 l0))) (Nat.sub N L1)

/-- One rise of `k` odd steps at a node, and everything below it. `rec` is the search one block deeper. -/
def riseCell (r N T i W Pw J : Nat) (tab : Nat → Nat) (last : Bool) (rec : Nat → Nat → Nat → Nat → Bool)
    (s L Q M k : Nat) : Bool :=
  !(Nat.ble (Nat.shiftLeft 1 k) M) ||
  (bif last then lastBlock r N T i W Pw J tab s L Q M k
   else
    valB (Nat.add s k) fun s1 =>
    valB (Nat.add L k) fun L1 =>
    valB (Nat.mul (Nat.pow 3 k) Q) fun Q3 =>
    valB (Nat.mul (Nat.pow 3 k) M) fun M3 =>
    candOK r N T (fallCand N L1 Q3 (Nat.pow J s1)) &&
    every (fun l0 =>
      !(posOK k l0 M3) ||
      rec s1 (Nat.add (Nat.add L1 l0) 1) (nextQ Q3 L1 l0) (nextM M3 k l0)) (Nat.sub N L1))

/-- A node with `d` blocks of the prefix still to come: `s` odd steps so far, length `L`, constant `Q`,
and `M` a bound for the valley plus one. -/
def node (r N T i W Pw J : Nat) (tab : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | d+1, s, L, Q, M =>
    candOK r N T (negMod (Nat.mul Q (Nat.pow J s)) (Nat.add N 1)) &&
    every (fun k0 => riseCell r N T i W Pw J tab (Nat.beq d 0) (node r N T i W Pw J tab d) s L Q M (Nat.add k0 1))
      (riseMax N T s L)

/-! ## The checker in ordinary notation -/

theorem negMod_eq (x e : ℕ) : negMod x e = (2 ^ e - x % 2 ^ e) % 2 ^ e := by
  unfold negMod
  change (1 <<< e - (x &&& (1 <<< e - 1))) &&& (1 <<< e - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

theorem negMod_lt (x e : ℕ) : negMod x e < 2 ^ e := by
  rw [negMod_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos e)

/-- If `a + b` is a multiple of `M` then `a mod M` is the negative of `b` modulo `M`. -/
theorem mod_eq_neg {a b M : ℕ} (hM : 0 < M) (h : M ∣ a + b) : a % M = (M - b % M) % M := by
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  have hd : M ∣ a % M + b % M := by
    have : (a % M + b % M) % M = 0 := by
      rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
    exact Nat.dvd_of_mod_eq_zero this
  rcases hd with ⟨c, hc⟩
  have hc2 : c < 2 := by
    by_contra hge
    have : M * 2 ≤ M * c := Nat.mul_le_mul_left M (by omega)
    omega
  interval_cases c
  · have h0 : b % M = 0 := by omega
    have h1 : a % M = 0 := by omega
    rw [h0, h1, Nat.sub_zero, Nat.mod_self]
  · have h1 : a % M = M - b % M := by omega
    rw [h1]
    by_cases hz : b % M = 0
    · omega
    · exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ## Arithmetic of the blocks -/

/-- One block in terms of the valleys plus one. -/
theorem block_link {x y a l : ℕ} (b : Block x y a l) :
    2 ^ (a + l) * (y + 1) = 3 ^ a * (x + 1) + 2 ^ a * (2 ^ l - 1) := by
  have h := b.link
  have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ l = c + 1 := ⟨2 ^ l - 1, by omega⟩
  rw [h, pow_add, hc, Nat.add_sub_cancel]
  ring

/-- The invariant of a prefix: `s` odd steps, length `L`, constant `Q`, from the start `x` to the valley `y`. -/
def Inv (s L Q x y : ℕ) : Prop := 3 ^ s * (x + 1) + Q = 2 ^ L * (y + 1)

theorem Inv.block {s L Q x y z k l : ℕ} (h : Inv s L Q x y) (b : Block y z k l) :
    Inv (s + k) (L + k + l) (3 ^ k * Q + 2 ^ (L + k) * (2 ^ l - 1)) x z := by
  unfold Inv at h ⊢
  have hb := block_link b
  calc 3 ^ (s + k) * (x + 1) + (3 ^ k * Q + 2 ^ (L + k) * (2 ^ l - 1))
      = 3 ^ k * (3 ^ s * (x + 1) + Q) + 2 ^ L * (2 ^ k * (2 ^ l - 1)) := by ring
    _ = 2 ^ L * (3 ^ k * (y + 1) + 2 ^ k * (2 ^ l - 1)) := by rw [h]; ring
    _ = 2 ^ (L + k + l) * (z + 1) := by rw [← hb]; ring

/-- `Js` inverts `3^s` modulo `2^Pw`. -/
def IsInv (Pw s Js : ℕ) : Prop := 3 ^ s * Js ≡ 1 [MOD 2 ^ Pw]

theorem isInv_pow {J Pw : ℕ} (hJ : 3 * J % 2 ^ Pw = 1) (s : ℕ) : IsInv Pw s (J ^ s) := by
  have h1 : 3 * J ≡ 1 [MOD 2 ^ Pw] := by
    unfold Nat.ModEq
    rw [hJ, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by
      rintro rfl
      rw [pow_zero, Nat.mod_one] at hJ
      exact absurd hJ (by decide)))]
  have h2 : (3 * J) ^ s ≡ 1 [MOD 2 ^ Pw] := by simpa using h1.pow s
  unfold IsInv
  rwa [← mul_pow]

theorem IsInv.mod {Pw s Js : ℕ} (h : IsInv Pw s Js) : IsInv Pw s (Js % 2 ^ Pw) := by
  unfold IsInv at h ⊢
  exact ((Nat.mod_modEq Js (2 ^ Pw)).mul_left (3 ^ s)).trans h

theorem IsInv.le {Pw s Js e : ℕ} (h : IsInv Pw s Js) (he : e ≤ Pw) : 3 ^ s * Js ≡ 1 [MOD 2 ^ e] :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 he) h

/-- The residue of `m` once `2^e` divides `3^s m + Q`, with any `C` that is `-Q` modulo `2^e`. -/
theorem residue_mul {Pw e s m Q C Js : ℕ} (hI : IsInv Pw s Js) (he : e ≤ Pw)
    (hd : 2 ^ e ∣ 3 ^ s * m + Q) (hC : 2 ^ e ∣ Q + C) : m % 2 ^ e = (C * Js) % 2 ^ e := by
  have h1 := hI.le he
  have h2 : 3 ^ s * m + Q ≡ C + Q [MOD 2 ^ e] := by
    have a : 3 ^ s * m + Q ≡ 0 [MOD 2 ^ e] := (Nat.modEq_zero_iff_dvd).mpr hd
    have b : C + Q ≡ 0 [MOD 2 ^ e] := (Nat.modEq_zero_iff_dvd).mpr (by rwa [Nat.add_comm])
    exact a.trans b.symm
  have h3 : 3 ^ s * m ≡ C [MOD 2 ^ e] := Nat.ModEq.add_right_cancel' Q h2
  have h4 : 3 ^ s * Js * m ≡ C * Js [MOD 2 ^ e] := by
    have := h3.mul_right Js
    rwa [show 3 ^ s * m * Js = 3 ^ s * Js * m by ring] at this
  have h5 : 3 ^ s * Js * m ≡ 1 * m [MOD 2 ^ e] := h1.mul_right m
  rw [one_mul] at h5
  exact h5.symm.trans h4

theorem dvd_add_negMod (Q e : ℕ) : 2 ^ e ∣ Q + negMod Q e := by
  rw [negMod_eq]
  have hlt := Nat.mod_lt Q (Nat.two_pow_pos e)
  have a : Q ≡ Q % 2 ^ e [MOD 2 ^ e] := (Nat.mod_modEq _ _).symm
  have b : (2 ^ e - Q % 2 ^ e) % 2 ^ e ≡ 2 ^ e - Q % 2 ^ e [MOD 2 ^ e] := Nat.mod_modEq _ _
  have c := a.add b
  rw [Nat.add_sub_cancel' hlt.le] at c
  exact (Nat.modEq_zero_iff_dvd).mp (c.trans ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl))

/-- The residue of `m` once `2^e` divides `3^s m + Q`. -/
theorem residue {Pw e s m Q Js : ℕ} (hI : IsInv Pw s Js) (he : e ≤ Pw) (hd : 2 ^ e ∣ 3 ^ s * m + Q) :
    m % 2 ^ e = negMod (Q * Js) e := by
  rw [negMod_eq]
  apply mod_eq_neg (Nat.two_pow_pos e)
  have h1 := hI.le he
  have h3 : (3 ^ s * m + Q) * Js ≡ 0 [MOD 2 ^ e] := by
    have : 3 ^ s * m + Q ≡ 0 [MOD 2 ^ e] := (Nat.modEq_zero_iff_dvd).mpr hd
    simpa using this.mul_right Js
  have h4 : (3 ^ s * m + Q) * Js = 3 ^ s * Js * m + Q * Js := by ring
  rw [h4] at h3
  have h5 : 3 ^ s * Js * m + Q * Js ≡ 1 * m + Q * Js [MOD 2 ^ e] := (h1.mul_right m).add_right _
  rw [one_mul] at h5
  exact (Nat.modEq_zero_iff_dvd).mp (h5.symm.trans h3)

/-- `3^s * negMod (u * Js) e + u` is a multiple of `2^e`. -/
theorem inv_negMod {Pw e s u Js : ℕ} (hI : IsInv Pw s Js) (he : e ≤ Pw) :
    2 ^ e ∣ 3 ^ s * negMod (u * Js) e + u := by
  have h1 := hI.le he
  have h2 : u * Js + negMod (u * Js) e ≡ 0 [MOD 2 ^ e] := (Nat.modEq_zero_iff_dvd).mpr (dvd_add_negMod _ _)
  have h3 : 3 ^ s * (u * Js + negMod (u * Js) e) ≡ 0 [MOD 2 ^ e] := by simpa using h2.mul_left (3 ^ s)
  have h4 : 3 ^ s * (u * Js + negMod (u * Js) e) = 3 ^ s * Js * u + 3 ^ s * negMod (u * Js) e := by ring
  rw [h4] at h3
  have h5 : 3 ^ s * Js * u + 3 ^ s * negMod (u * Js) e ≡ 1 * u + 3 ^ s * negMod (u * Js) e [MOD 2 ^ e] :=
    (h1.mul_right u).add_right _
  rw [one_mul] at h5
  rw [Nat.add_comm]
  exact (Nat.modEq_zero_iff_dvd).mp (h5.symm.trans h3)

/-! ## Candidates -/

theorem candOK_sound {r N T x : ℕ} (hr : 1 ≤ r) (ho : x % 2 = 1) (hx : x + 1 ≤ 2 ^ N)
    (h : candOK r N T (x + 1) = true) : steps r x ≤ T - 1 := by
  unfold candOK at h
  have h0 : Nat.beq (x + 1) 0 = false := rfl
  have h1 : Nat.beq (Nat.land (x + 1) 1) 1 = false := by
    have : Nat.land (x + 1) 1 = 0 := by
      change (x + 1) &&& 1 = 0
      rw [Nat.and_one_is_mod]; omega
    rw [this]; rfl
  have h2 : Nat.ble (x + 1) (Nat.shiftLeft 1 N) = true := by
    apply Nat.ble_eq_true_of_le
    change x + 1 ≤ 1 <<< N
    rwa [Nat.one_shiftLeft]
  rw [h0, h1, h2] at h
  simp only [Bool.false_or, Bool.not_true] at h
  have h3 := replay_sound h
  rwa [Nat.sub_eq, Nat.sub_add_cancel hr, Nat.sub_eq, Nat.sub_eq, Nat.add_sub_cancel] at h3

/-- A rise that passes bit `N` leaves one start. -/
theorem rise_overflow {Pw N s L Q x y Js : ℕ} (hI : IsInv Pw s Js) (hP : N + 1 ≤ Pw) (hinv : Inv s L Q x y)
    (hL : L ≤ N) (hd : 2 ^ (N + 1 - L) ∣ y + 1) (hx : x + 1 ≤ 2 ^ N) :
    x + 1 = negMod (Q * Js) (N + 1) := by
  have hdv : 2 ^ (N + 1) ∣ 3 ^ s * (x + 1) + Q := by
    rw [hinv, show N + 1 = L + (N + 1 - L) by omega, pow_add]
    exact Nat.mul_dvd_mul_left _ hd
  have h := residue hI hP hdv
  have hlt : x + 1 < 2 ^ (N + 1) := by rw [pow_succ]; omega
  rwa [Nat.mod_eq_of_lt hlt] at h

/-- A fall that passes bit `N` leaves one start. -/
theorem fall_overflow {Pw N s L Q x y z k l Js : ℕ} (hI : IsInv Pw (s + k) Js) (hP : N + 1 ≤ Pw)
    (hinv : Inv s L Q x y) (b : Block y z k l) (hl : N + 1 ≤ L + k + l) (hx : x + 1 ≤ 2 ^ N) :
    x + 1 = ((2 ^ (L + k) + negMod (3 ^ k * Q) (N + 1)) * Js) % 2 ^ (N + 1) := by
  have hi2 := hinv.block b
  unfold Inv at hi2
  have hdv : 2 ^ (N + 1) ∣ 3 ^ (s + k) * (x + 1) + (3 ^ k * Q + 2 ^ (L + k) * (2 ^ l - 1)) := by
    rw [hi2]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hl) _
  have hC : 2 ^ (N + 1) ∣ (3 ^ k * Q + 2 ^ (L + k) * (2 ^ l - 1)) + (2 ^ (L + k) + negMod (3 ^ k * Q) (N + 1)) := by
    have e1 : (3 ^ k * Q + 2 ^ (L + k) * (2 ^ l - 1)) + (2 ^ (L + k) + negMod (3 ^ k * Q) (N + 1))
        = (3 ^ k * Q + negMod (3 ^ k * Q) (N + 1)) + 2 ^ (L + k + l) := by
      obtain ⟨c, hc⟩ : ∃ c, 2 ^ l = c + 1 := ⟨2 ^ l - 1, by have := Nat.one_le_two_pow (n := l); omega⟩
      rw [pow_add 2 (L + k) l, hc, Nat.add_sub_cancel]; ring
    rw [e1]
    exact Nat.dvd_add (dvd_add_negMod _ _) (Nat.pow_dvd_pow 2 hl)
  have h := residue_mul hI hP hdv hC
  have hlt : x + 1 < 2 ^ (N + 1) := by rw [pow_succ]; omega
  rwa [Nat.mod_eq_of_lt hlt] at h

/-! ## Lanes -/

open Collatz.PackedSieve (pkf pkf_add pkf_mul pkf_const pkf_and pkf_inj pkf_congr)

/-- The number with a one in every lane. -/
theorem repunit {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : (B ^ n - 1) / (B - 1) = pkf B n (fun _ => 1) := by
  have key : ∀ n, (B - 1) * pkf B n (fun _ => 1) = B ^ n - 1 := by
    intro n
    induction n with
    | zero => simp [pkf]
    | succ n ih =>
      have hpos : 1 ≤ B ^ n := Nat.one_le_pow _ _ (by omega)
      have e : pkf B (n + 1) (fun _ => 1) = 1 + B * pkf B n (fun _ => 1) := rfl
      rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih, pow_succ]
      obtain ⟨c, hc⟩ : ∃ c, B = c + 2 := ⟨B - 2, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, B ^ n = d + 1 := ⟨B ^ n - 1, by omega⟩
      rw [hd, hc]
      simp only [Nat.add_sub_cancel]
      have : (c + 2) - 1 = c + 1 := by omega
      rw [this]
      have h2 : (d + 1) * (c + 2) - 1 = (c + 1) + (c + 2) * d := by
        have : (d + 1) * (c + 2) = (c + 1) + (c + 2) * d + 1 := by ring
        omega
      rw [h2]
  rw [← key n]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- One lane-wise comparison: if the guard bits all survive, no lane lies in the window. -/
theorem lanes_sound {W m w a n : ℕ} {K : ℕ → ℕ} (hW : m + 2 ≤ W) (hw : w < m)
    (hK : ∀ j < n, K j < 2 ^ m) (ha : a < 2 ^ m)
    (h : ((((pkf (2 ^ W) n K + a * pkf (2 ^ W) n (fun _ => 1)) &&& ((2 ^ m - 1) * pkf (2 ^ W) n (fun _ => 1)))
          + (2 ^ (W - 1) - 2 ^ w - 1) * pkf (2 ^ W) n (fun _ => 1)) &&& (pkf (2 ^ W) n (fun _ => 1) * 2 ^ (W - 1)))
        = pkf (2 ^ W) n (fun _ => 1) * 2 ^ (W - 1)) :
    ∀ j < n, 2 ^ w < (a + K j) % 2 ^ m := by
  have hm1 : 2 ^ m * 2 ≤ 2 ^ (W - 1) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hW1 : 2 ^ (W - 1) * 2 = 2 ^ W := by
    rw [← pow_succ]; congr 1; omega
  have hwm : 2 ^ w * 2 ≤ 2 ^ m := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  set C := 2 ^ (W - 1) - 2 ^ w - 1 with hC
  have e1 : pkf (2 ^ W) n K + a * pkf (2 ^ W) n (fun _ => 1) = pkf (2 ^ W) n (fun j => K j + a) := by
    rw [pkf_add (2 ^ W) n K (fun _ => a), pkf_const (2 ^ W) n a, Nat.mul_comm a]
  have e2 : (2 ^ m - 1) * pkf (2 ^ W) n (fun _ => 1) = pkf (2 ^ W) n (fun _ => 2 ^ m - 1) := by
    rw [pkf_const (2 ^ W) n (2 ^ m - 1), Nat.mul_comm]
  have e3 : C * pkf (2 ^ W) n (fun _ => 1) = pkf (2 ^ W) n (fun _ => C) := by
    rw [pkf_const (2 ^ W) n C, Nat.mul_comm]
  have e4 : pkf (2 ^ W) n (fun _ => 1) * 2 ^ (W - 1) = pkf (2 ^ W) n (fun _ => 2 ^ (W - 1)) :=
    (pkf_const (2 ^ W) n (2 ^ (W - 1))).symm
  rw [e1, e2, e3, e4] at h
  have hv : ∀ j, (K j + a) &&& (2 ^ m - 1) = (K j + a) % 2 ^ m := fun j => Nat.and_two_pow_sub_one_eq_mod _ _
  have hlt : ∀ j, (K j + a) % 2 ^ m < 2 ^ m := fun j => Nat.mod_lt _ (Nat.two_pow_pos m)
  have a1 := pkf_and (w := W) (L := n) (f := fun j => K j + a) (g := fun _ => 2 ^ m - 1)
    (fun j hj => by have := hK j hj; omega) (fun _ _ => by omega)
  rw [a1] at h
  have a2 := pkf_add (2 ^ W) n (fun j => (K j + a) &&& (2 ^ m - 1)) (fun _ => C)
  rw [← a2] at h
  have a3 := pkf_and (w := W) (L := n) (f := fun j => ((K j + a) &&& (2 ^ m - 1)) + C) (g := fun _ => 2 ^ (W - 1))
    (fun j _ => by
      show ((K j + a) &&& (2 ^ m - 1)) + C < 2 ^ W
      rw [hv j]; have := hlt j; omega) (fun _ _ => by omega)
  rw [a3] at h
  intro j hj
  have hj' := pkf_inj (f := fun j => (((K j + a) &&& (2 ^ m - 1)) + C) &&& 2 ^ (W - 1)) (g := fun _ => 2 ^ (W - 1))
    (fun i _ => lt_of_le_of_lt Nat.and_le_right (by omega)) (fun _ _ => by omega) h j hj
  simp only [hv] at hj'
  have hge : 2 ^ (W - 1) ≤ (K j + a) % 2 ^ m + C := by
    have := @Nat.and_le_left ((K j + a) % 2 ^ m + C) (2 ^ (W - 1))
    omega
  rw [Nat.add_comm a (K j)]
  omega

/-- The lanes of a list, lowest first. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => k + B * pack B ks

theorem pack_eq_pkf (B : ℕ) (l : List ℕ) : pack B l = pkf B l.length (fun j => l.getD j 0) := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    show k + B * pack B ks = (k :: ks).getD 0 0 + B * pkf B ks.length (fun j => (k :: ks).getD (j + 1) 0)
    rw [ih]
    rfl

/-- Reading one lane. -/
theorem pkf_lane {W : ℕ} : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ W) → ∀ j < n,
    (pkf (2 ^ W) n f / 2 ^ (j * W)) % 2 ^ W = f j := by
  intro n
  induction n with
  | zero => intro f _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro f hf j hj
    have h0 := hf 0 (Nat.succ_pos n)
    show ((f 0 + 2 ^ W * pkf (2 ^ W) n (fun i => f (i + 1))) / 2 ^ (j * W)) % 2 ^ W = f j
    cases j with
    | zero =>
      rw [Nat.zero_mul, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      have e : 2 ^ ((j + 1) * W) = 2 ^ W * 2 ^ (j * W) := by rw [← pow_add]; congr 1; ring
      rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt h0,
        Nat.zero_add]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) j (Nat.lt_of_succ_lt_succ hj)

theorem slowLanes_sound {r N T W m V c0 a L : ℕ} : ∀ n, slowLanes r N T W m V c0 a L n = true → ∀ j < n,
    (a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m ≤ 2 ^ (N - L) →
    candOK r N T (c0 + ((a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m) * 2 ^ L) = true := by
  intro n
  induction n with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro h j hj hle
    rw [slowLanes, valB_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · have h1 := h.1
      have e : Nat.land (Nat.add a (Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1)))
          (Nat.sub (Nat.shiftLeft 1 m) 1) = (a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m := by
        show (a + ((V >>> (j * W)) &&& (1 <<< W - 1))) &&& (1 <<< m - 1) = _
        rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow]
      rw [e] at h1
      have hb : Nat.ble ((a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m) (Nat.shiftLeft 1 (Nat.sub N L)) = true := by
        apply Nat.ble_eq_true_of_le
        show _ ≤ 1 <<< (N - L)
        rwa [Nat.one_shiftLeft]
      rw [hb] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      have e2 : Nat.add c0 (Nat.shiftLeft ((a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m) L)
          = c0 + ((a + (V / 2 ^ (j * W)) % 2 ^ W) % 2 ^ m) * 2 ^ L := by
        show c0 + _ <<< L = _
        rw [Nat.shiftLeft_eq]
      rwa [e2] at h1
    · exact ih h.2 j hlt hle

/-- The keys of the tails after a prefix with `s` odd steps: the last rise alone, or one block and the last rise. -/
def tailKeys (N T i J s : ℕ) : List ℕ :=
  0 :: (List.range (T - s - 1)).flatMap fun k0 =>
    if 2 ^ (k0 + 1) ≤ mmax N i s then
      ((List.range (Nat.log2 (3 ^ (k0 + 1) * mmax N i s))).filter fun l0 =>
          decide (2 ^ (k0 + 1 + (l0 + 1)) * (2 ^ (T - s - (k0 + 1)) - 1) ≤ 3 ^ (k0 + 1) * mmax N i s)).map fun l0 =>
        negMod (2 ^ (k0 + 1) * (2 ^ (l0 + 1) - 1) * J ^ (s + (k0 + 1))) (mu N T s)
    else []

theorem zero_mem_tailKeys (N T i J s : ℕ) : 0 ∈ tailKeys N T i J s := List.mem_cons_self

theorem mem_tailKeys {N T i J s k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ T - s - 1) (hM : 2 ^ k ≤ mmax N i s)
    (hl1 : 1 ≤ l) (hc : 2 ^ (k + l) * (2 ^ (T - s - k) - 1) ≤ 3 ^ k * mmax N i s) :
    negMod (2 ^ k * (2 ^ l - 1) * J ^ (s + k)) (mu N T s) ∈ tailKeys N T i J s := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by omega⟩
  unfold tailKeys
  apply List.mem_cons_of_mem
  rw [List.mem_flatMap]
  refine ⟨k0, List.mem_range.mpr (by omega), ?_⟩
  rw [if_pos hM, List.mem_map]
  refine ⟨l0, ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr ?_, by simpa using hc⟩
  -- 2^(k+l) ≤ 3^k * mmax, so k + l ≤ log2
  have hpos : 1 ≤ 2 ^ (T - s - (k0 + 1)) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ (T - s - (k0 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : 2 ^ (k0 + 1 + (l0 + 1)) ≤ 3 ^ (k0 + 1) * mmax N i s :=
    le_trans (Nat.le_mul_of_pos_right _ hpos) hc
  have hne : 3 ^ (k0 + 1) * mmax N i s ≠ 0 := by
    have := Nat.two_pow_pos (k0 + 1 + (l0 + 1)); omega
  have h3 := (Nat.le_log2 hne).mpr h2
  omega

theorem mu_le_left (N T s : ℕ) : mu N T s ≤ N + 1 := by
  unfold mu
  cases h : Nat.ble (Nat.add N 1) (Nat.sub T s) with
  | true => exact Nat.le_refl _
  | false =>
    have hn : ¬ (N + 1 ≤ T - s) := fun hle => by
      have hb : Nat.ble (Nat.add N 1) (Nat.sub T s) = true := Nat.ble_eq_true_of_le hle
      rw [h] at hb
      exact absurd hb (by decide)
    show T - s ≤ N + 1
    omega

theorem mu_le_right (N T s : ℕ) : mu N T s ≤ T - s := by
  unfold mu
  cases h : Nat.ble (Nat.add N 1) (Nat.sub T s) with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl _

theorem lt_mu {N T s L : ℕ} (hTN : N < T) (hsL : s ≤ L) (hL : L ≤ N) : N - L < mu N T s := by
  unfold mu
  cases h : Nat.ble (Nat.add N 1) (Nat.sub T s) with
  | true => show N - L < N + 1; omega
  | false => show N - L < T - s; omega

theorem tailKeys_lt {N T i J s K : ℕ} (h : K ∈ tailKeys N T i J s) : K < 2 ^ mu N T s := by
  unfold tailKeys at h
  rcases List.mem_cons.mp h with rfl | h
  · exact Nat.two_pow_pos _
  · rw [List.mem_flatMap] at h
    obtain ⟨k0, _, h⟩ := h
    split at h
    · rw [List.mem_map] at h
      obtain ⟨l0, _, rfl⟩ := h
      exact negMod_lt _ _
    · exact absurd h List.not_mem_nil

/-- Under the invariant, a start whose last two rises complete `T` odd steps has its quotient by `2^L` equal to
the offset of the prefix plus the key of a tail. -/
theorem key_exists {N T i J Pw s L Q x y Js : ℕ} (hJ : 3 * J % 2 ^ Pw = 1) (hPw : N + 1 ≤ Pw)
    (hJs : IsInv Pw s Js) (hy : y % 2 = 1) (hinv : Inv s L Q x y) (hL : L ≤ N) (hsL : s ≤ L) (hTN : N < T)
    (hx : x + 1 ≤ 2 ^ N) (hM : y + 1 ≤ mmax N i s) (hT : T ≤ s + steps 2 y) :
    ∃ K ∈ tailKeys N T i J s,
      (x + 1) / 2 ^ L = (offs (mu N T s) (3 ^ s) Js L Q + K) % 2 ^ mu N T s := by
  set m := mu N T s with hm
  have hmP : m ≤ Pw := le_trans (mu_le_left N T s) hPw
  have hmT : m ≤ T - s := mu_le_right N T s
  have hwm : N - L < m := lt_mu hTN hsL hL
  set t := (x + 1) / 2 ^ L with ht
  have hc0 : (x + 1) % 2 ^ L = lowPart Js L Q := by
    unfold lowPart
    exact residue hJs (le_trans hL (by omega)) (by rw [hinv]; exact Dvd.intro _ rfl)
  have hsplit : lowPart Js L Q + 2 ^ L * t = x + 1 := by rw [← hc0]; exact Nat.mod_add_div _ _
  have htle : t ≤ 2 ^ (N - L) := by
    apply Nat.div_le_of_le_mul
    rw [← pow_add, Nat.add_sub_cancel' hL]; exact hx
  have htlt : t < 2 ^ m := lt_of_le_of_lt htle (Nat.pow_lt_pow_right (by decide) hwm)
  -- the valley in terms of t
  set y1 := (3 ^ s * lowPart Js L Q + Q) / 2 ^ L with hy1
  have hval : y + 1 = y1 + 3 ^ s * t := by
    have e : 3 ^ s * lowPart Js L Q + Q + 2 ^ L * (3 ^ s * t) = 2 ^ L * (y + 1) := by
      rw [← hinv, ← hsplit]; ring
    have hle : 3 ^ s * t ≤ y + 1 := by
      have : 2 ^ L * (3 ^ s * t) ≤ 2 ^ L * (y + 1) := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos L)
    have e2 : 3 ^ s * lowPart Js L Q + Q = 2 ^ L * (y + 1 - 3 ^ s * t) := by
      rw [Nat.mul_sub]; omega
    have : y1 = y + 1 - 3 ^ s * t := by
      rw [hy1, e2]; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos L)
    omega
  have hoffs : offs m (3 ^ s) Js L Q = negMod (y1 * Js) m := by
    unfold offs
    show negMod (((3 ^ s * lowPart Js L Q + Q) >>> L) * Js) m = _
    rw [Nat.shiftRight_eq_div_pow]
  have ha := inv_negMod (u := y1) hJs hmP
  rw [← hoffs] at ha
  -- the blocks of the tail
  obtain ⟨l, b, hz⟩ := block hy
  have hsteps : steps 2 y = rise y + rise (next y) := by simp [steps]
  rw [hsteps] at hT
  by_cases hA : T - s ≤ rise y
  · -- the first rise of the tail completes T
    refine ⟨0, zero_mem_tailKeys _ _ _ _ _, ?_⟩
    have hd : 2 ^ m ∣ 3 ^ s * t + y1 := by
      rw [Nat.add_comm, ← hval]
      exact dvd_trans (Nat.pow_dvd_pow 2 (le_trans hmT hA)) b.div
    have h1 := residue hJs hmP hd
    rw [Nat.mod_eq_of_lt htlt] at h1
    rw [Nat.add_zero, hoffs, Nat.mod_eq_of_lt (negMod_lt _ _)]
    exact h1
  · -- one block, then the last rise
    have hk : rise y ≤ T - s - 1 := by omega
    set k := rise y with hkdef
    set z := next y with hzdef
    have hrz : T - s - k ≤ rise z := by omega
    have hdz : 2 ^ (T - s - k) ∣ z + 1 := dvd_trans (Nat.pow_dvd_pow 2 hrz) pow_padicValNat_dvd
    have hlink := block_link b
    have hIk : IsInv Pw (s + k) (J ^ (s + k)) := isInv_pow hJ _
    refine ⟨negMod (2 ^ k * (2 ^ l - 1) * J ^ (s + k)) m, ?_, ?_⟩
    · -- the key is in the list
      have hk1 : 1 ≤ k := b.up
      have hl1 : 1 ≤ l := b.down
      have hMk : 2 ^ k ≤ mmax N i s := le_trans (Nat.le_of_dvd (Nat.succ_pos y) b.div) hM
      have hzE : 2 ^ (T - s - k) ≤ z + 1 := Nat.le_of_dvd (Nat.succ_pos z) hdz
      have hP : 2 ^ k * (2 ^ l - 1) ≤ 2 ^ (k + l) := by
        rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h1 : 2 ^ (k + l) * 2 ^ (T - s - k) ≤ 3 ^ k * (y + 1) + 2 ^ (k + l) := by
        calc 2 ^ (k + l) * 2 ^ (T - s - k) ≤ 2 ^ (k + l) * (z + 1) := Nat.mul_le_mul_left _ hzE
          _ = 3 ^ k * (y + 1) + 2 ^ k * (2 ^ l - 1) := hlink
          _ ≤ 3 ^ k * (y + 1) + 2 ^ (k + l) := Nat.add_le_add_left hP _
      have h2 : 2 ^ (k + l) * (2 ^ (T - s - k) - 1) ≤ 3 ^ k * mmax N i s := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : 3 ^ k * (y + 1) ≤ 3 ^ k * mmax N i s := Nat.mul_le_mul_left _ hM
        omega
      exact mem_tailKeys hk1 hk hMk hl1 h2
    · -- the congruence
      have hd : 2 ^ m ∣ 3 ^ k * (y + 1) + 2 ^ k * (2 ^ l - 1) := by
        rw [← hlink]
        have : 2 ^ m ∣ 2 ^ (k + l) * 2 ^ (T - s - k) := by
          rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
        exact dvd_trans this (Nat.mul_dvd_mul_left _ hdz)
      set key := negMod (2 ^ k * (2 ^ l - 1) * J ^ (s + k)) m with hkey
      have hkd := inv_negMod (u := 2 ^ k * (2 ^ l - 1)) hIk hmP
      rw [← hkey] at hkd
      set a := offs m (3 ^ s) Js L Q with hadef
      have e1 : 3 ^ k * (y + 1) + 2 ^ k * (2 ^ l - 1)
          = 3 ^ (s + k) * t + (3 ^ k * y1 + 2 ^ k * (2 ^ l - 1)) := by rw [hval]; ring
      have e2 : 3 ^ (s + k) * (a + key) + (3 ^ k * y1 + 2 ^ k * (2 ^ l - 1))
          = 3 ^ k * (3 ^ s * a + y1) + (3 ^ (s + k) * key + 2 ^ k * (2 ^ l - 1)) := by ring
      have hd2 : 2 ^ m ∣ 3 ^ (s + k) * (a + key) + (3 ^ k * y1 + 2 ^ k * (2 ^ l - 1)) := by
        rw [e2]; exact Nat.dvd_add (Dvd.dvd.mul_left ha _) hkd
      rw [e1] at hd
      have hmod : 3 ^ (s + k) * t ≡ 3 ^ (s + k) * (a + key) [MOD 2 ^ m] := by
        have p := (Nat.modEq_zero_iff_dvd).mpr hd
        have q := (Nat.modEq_zero_iff_dvd).mpr hd2
        exact Nat.ModEq.add_right_cancel' _ (p.trans q.symm)
      have hcop : Nat.gcd (2 ^ m) (3 ^ (s + k)) = 1 :=
        Nat.Coprime.pow _ _ (by decide)
      have h3 := Nat.ModEq.cancel_left_of_coprime hcop hmod
      have h4 : t % 2 ^ m = (a + key) % 2 ^ m := h3
      rwa [Nat.mod_eq_of_lt htlt] at h4

theorem getD_of_lt {l : List ℕ} {j : ℕ} (h : j < l.length) : l.getD j 0 = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The start plus one splits at bit `L` into the residue the prefix fixes and a quotient of `N - L` bits. -/
theorem split_start {Pw N s L Q x y Js : ℕ} (hPw : N + 1 ≤ Pw) (hJs : IsInv Pw s Js) (hinv : Inv s L Q x y)
    (hL : L ≤ N) (hx : x + 1 ≤ 2 ^ N) :
    lowPart Js L Q + (x + 1) / 2 ^ L * 2 ^ L = x + 1 ∧ (x + 1) / 2 ^ L ≤ 2 ^ (N - L) := by
  have hc0 : (x + 1) % 2 ^ L = lowPart Js L Q := by
    unfold lowPart
    exact residue hJs (le_trans hL (by omega)) (by rw [hinv]; exact Dvd.intro _ rfl)
  refine ⟨by rw [← hc0]; exact Nat.mod_add_div' _ _, ?_⟩
  apply Nat.div_le_of_le_mul
  rw [← pow_add, Nat.add_sub_cancel' hL]; exact hx

/-- A prefix that passes the leaf test has fewer than `T` odd steps in all. -/
theorem leaf_sound {r N T W n V R MR GR Js L Q Pw i J s x y : ℕ}
    (hr : 1 ≤ r) (hW : W = N + 3) (hPw : N + 1 ≤ Pw) (hJ : 3 * J % 2 ^ Pw = 1)
    (hn : n = (tailKeys N T i J s).length) (hV : V = pack (2 ^ W) (tailKeys N T i J s))
    (hR : R = pkf (2 ^ W) n (fun _ => 1)) (hMR : MR = (2 ^ mu N T s - 1) * R) (hGR : GR = R * 2 ^ (W - 1))
    (hJs : IsInv Pw s Js) (ho : x % 2 = 1) (hx : x + 1 ≤ 2 ^ N) (hy : y % 2 = 1) (hinv : Inv s L Q x y)
    (hL : L ≤ N) (hsL : s ≤ L) (hTN : N < T) (hM : y + 1 ≤ mmax N i s) (hsteps : steps r x = s + steps 2 y)
    (h : leaf r N T W (mu N T s) n V R MR GR (3 ^ s) Js L Q = true) : steps r x ≤ T - 1 := by
  by_contra hcon
  have hT : T ≤ s + steps 2 y := by omega
  obtain ⟨K, hK, ht⟩ := key_exists hJ hPw hJs hy hinv hL hsL hTN hx hM hT
  obtain ⟨hsplit, htle⟩ := split_start hPw hJs hinv hL hx
  set m := mu N T s with hm
  set a := offs m (3 ^ s) Js L Q with ha
  set keys := tailKeys N T i J s with hkeys
  have hwm : N - L < m := lt_mu hTN hsL hL
  have halt : a < 2 ^ m := by rw [ha]; unfold offs; exact negMod_lt _ _
  obtain ⟨j, hjl, hKj⟩ := List.mem_iff_getElem.mp hK
  have hj : j < n := by rw [hn]; exact hjl
  have hgetD : keys.getD j 0 = K := by rw [getD_of_lt hjl]; exact hKj
  have hVp : V = pkf (2 ^ W) n (fun j => keys.getD j 0) := by rw [hV, pack_eq_pkf, hn]
  have hKlt : ∀ j < n, keys.getD j 0 < 2 ^ m := by
    intro j hj
    have hjl : j < keys.length := by rw [← hn]; exact hj
    rw [getD_of_lt hjl]
    exact tailKeys_lt (List.getElem_mem hjl)
  have hmW : 2 ^ m ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by have := mu_le_left N T s; omega)
  unfold leaf at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have h1 := Nat.eq_of_beq_eq_true h
    have h2 : (((V + a * R) &&& MR) + ((1 <<< (W - 1)) - (1 <<< (N - L)) - 1) * R) &&& GR = GR := h1
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, hVp, hMR, hGR, hR] at h2
    have h3 := lanes_sound (W := W) (m := m) (w := N - L) (a := a) (n := n) (K := fun j => keys.getD j 0)
      (by have := mu_le_left N T s; omega) hwm hKlt halt h2 j hj
    rw [hgetD, ← ht] at h3
    omega
  · have hlane : (V / 2 ^ (j * W)) % 2 ^ W = K := by
      rw [hVp, pkf_lane n _ (fun i hi => lt_of_lt_of_le (hKlt i hi) hmW) j hj, hgetD]
    have h1 := slowLanes_sound n h j hj (by rw [hlane, ← ht]; exact htle)
    rw [hlane, ← ht, hsplit] at h1
    exact hcon (candOK_sound hr ho hx h1)

/-! ## The helpers in ordinary notation -/

theorem fallCand_eq (N L1 Q3 Js : ℕ) :
    fallCand N L1 Q3 Js = ((2 ^ L1 + negMod Q3 (N + 1)) * Js) % 2 ^ (N + 1) := by
  unfold fallCand
  show ((1 <<< L1 + negMod Q3 (N + 1)) * Js) &&& (1 <<< (N + 1) - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem nextQ_eq (Q3 L1 l0 : ℕ) : nextQ Q3 L1 l0 = Q3 + 2 ^ L1 * (2 ^ (l0 + 1) - 1) := by
  unfold nextQ
  show Q3 + (1 <<< L1) * (2 <<< l0 - 1) = _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, pow_succ, Nat.mul_comm 2]

theorem nextM_eq (M3 k l0 : ℕ) : nextM M3 k l0 = M3 / 2 ^ (k + l0 + 1) + 1 := by
  unfold nextM
  show M3 >>> (k + l0 + 1) + 1 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem posOK_of_le {k l0 M3 : ℕ} (h : 2 ^ (k + l0 + 1) ≤ M3) : posOK k l0 M3 = true := by
  unfold posOK
  apply Nat.ble_eq_true_of_le
  show 1 <<< (k + l0 + 1) ≤ M3
  rwa [Nat.one_shiftLeft]

theorem repR_eq {W : ℕ} (hW : 1 ≤ W) (n : ℕ) : repR n W = pkf (2 ^ W) n (fun _ => 1) := by
  unfold repR
  show (1 <<< (W * n) - 1) / (1 <<< W - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  exact repunit (by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
    simpa using this) n

theorem maskR_eq (m R : ℕ) : maskR m R = (2 ^ m - 1) * R := by
  unfold maskR
  show (1 <<< m - 1) * R = _
  rw [Nat.one_shiftLeft]

theorem guardR_eq (R W : ℕ) : guardR R W = R * 2 ^ (W - 1) := by
  unfold guardR
  show R <<< (W - 1) = _
  rw [Nat.shiftLeft_eq]

theorem invMod_eq (J s Pw : ℕ) : invMod J s Pw = J ^ s % 2 ^ Pw := by
  unfold invMod
  show (J ^ s) &&& (1 <<< Pw - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem tabCount_eq (X : ℕ) : tabCount X = X % 2 ^ 32 := by
  unfold tabCount
  exact Nat.and_two_pow_sub_one_eq_mod X 32

theorem tabLanes_eq (X : ℕ) : tabLanes X = X / 2 ^ 32 := by
  unfold tabLanes
  show X >>> 32 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem le_riseMax {N T s L k : ℕ} (h1 : k ≤ T - s - 1) (h2 : k ≤ N - L) : k ≤ riseMax N T s L := by
  unfold riseMax
  cases Nat.ble (Nat.sub (Nat.sub T s) 1) (Nat.sub N L) with
  | true => exact h1
  | false => exact h2

/-- The table for `s` holds the count and the packed keys of the tails. -/
def TabOK (N T i W J : ℕ) (tab : ℕ → ℕ) (s : ℕ) : Prop :=
  (tailKeys N T i J s).length < 2 ^ 32 ∧
  tab s = (tailKeys N T i J s).length + 2 ^ 32 * pack (2 ^ W) (tailKeys N T i J s)

theorem TabOK.count {N T i W J s : ℕ} {tab : ℕ → ℕ} (h : TabOK N T i W J tab s) :
    tabCount (tab s) = (tailKeys N T i J s).length := by
  rw [tabCount_eq, h.2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1]

theorem TabOK.lanes {N T i W J s : ℕ} {tab : ℕ → ℕ} (h : TabOK N T i W J tab s) :
    tabLanes (tab s) = pack (2 ^ W) (tailKeys N T i J s) := by
  rw [tabLanes_eq, h.2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt h.1, Nat.zero_add]

/-- Sizes around one block. -/
theorem block_bounds {y z k l M : ℕ} (b : Block y z k l) (hz : z % 2 = 1) (hM : y + 1 ≤ M) :
    2 ^ (k + l) ≤ 3 ^ k * M ∧ z + 1 ≤ 3 ^ k * M / 2 ^ (k + l) + 1 ∧ 2 ^ k ≤ M := by
  have hlink := block_link b
  have hP : 2 ^ k * (2 ^ l - 1) + 2 ^ k = 2 ^ (k + l) := by
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ l = c + 1 := ⟨2 ^ l - 1, by have := Nat.one_le_two_pow (n := l); omega⟩
    rw [pow_add, hc, Nat.add_sub_cancel]; ring
  have h1 : 2 ^ (k + l) * z + 2 ^ k = 3 ^ k * (y + 1) := by
    rw [Nat.mul_add, Nat.mul_one] at hlink
    omega
  have h2 : 2 ^ (k + l) * z ≤ 3 ^ k * M :=
    le_trans (Nat.le.intro h1) (Nat.mul_le_mul_left _ hM)
  have hz1 : 1 ≤ z := by omega
  refine ⟨le_trans (Nat.le_mul_of_pos_right _ hz1) h2, ?_, le_trans (Nat.le_of_dvd (Nat.succ_pos y) b.div) hM⟩
  have : z ≤ 3 ^ k * M / 2 ^ (k + l) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rwa [Nat.mul_comm])
  omega

/-! ## Soundness of the loops -/

theorem lastBlock_sound {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} {s L Q M k x y z l : ℕ}
    (hr : 1 ≤ r) (hW : W = N + 3) (hPw : N + 1 ≤ Pw) (hJ : 3 * J % 2 ^ Pw = 1)
    (htab : ∀ s, s < T → TabOK N T i W J tab s)
    (h : lastBlock r N T i W Pw J tab s L Q M k = true)
    (ho : x % 2 = 1) (hx : x + 1 ≤ 2 ^ N) (hinv : Inv s L Q x y)
    (hsL : s ≤ L) (hTN : N < T) (hM : y + 1 ≤ M)
    (b : Block y z k l) (hz : z % 2 = 1) (hkL : L + k ≤ N) (hkT : s + k < T)
    (hsteps : steps r x = (s + k) + steps 2 z) : steps r x ≤ T - 1 := by
  obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by have := b.down; omega⟩
  unfold lastBlock at h
  simp only [valB_eq, Bool.and_eq_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq] at h
  obtain ⟨hc, he⟩ := h
  have hIs : IsInv Pw (s + k) (invMod J (s + k) Pw) := by rw [invMod_eq]; exact (isInv_pow hJ _).mod
  by_cases hl : N + 1 ≤ L + k + (l0 + 1)
  · have e := fall_overflow hIs hPw hinv b hl hx
    rw [fallCand_eq, ← e] at hc
    exact candOK_sound hr ho hx hc
  · have hb := every_at he (i := l0) (by omega)
    obtain ⟨hpos, hzM, _⟩ := block_bounds b hz hM
    rw [posOK_of_le (by simpa [Nat.add_assoc] using hpos)] at hb
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hb
    obtain ⟨hsz, hleaf⟩ := hb
    have hsz' := Nat.le_of_ble_eq_true hsz
    rw [nextM_eq] at hsz'
    have ht := htab (s + k) hkT
    have hinv2 := hinv.block b
    rw [nextQ_eq] at hleaf
    exact leaf_sound (i := i) (J := J) (Pw := Pw) hr hW hPw hJ ht.count ht.lanes
      (by rw [repR_eq (by omega)]) (by rw [maskR_eq]) (by rw [guardR_eq])
      hIs ho hx hz hinv2 (by omega) (by omega) hTN (le_trans hzM (by simpa [Nat.add_assoc] using hsz')) hsteps hleaf

/-- A node with at least one block of the prefix to come. -/
theorem node_sound {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} (hr : 1 ≤ r) (hW : W = N + 3) (hPw : N + 1 ≤ Pw)
    (hJ : 3 * J % 2 ^ Pw = 1) (hTN : N < T) (htab : ∀ s, s < T → TabOK N T i W J tab s) :
    ∀ (d s L Q M x y : ℕ), node r N T i W Pw J tab (d + 1) s L Q M = true →
      x % 2 = 1 → x + 1 ≤ 2 ^ N → y % 2 = 1 → Inv s L Q x y → L ≤ N → s ≤ L → s < T → y + 1 ≤ M →
      steps r x = s + steps (d + 3) y → steps r x ≤ T - 1 := by
  intro d
  induction d with
  | zero =>
    intro s L Q M x y h ho hx hy hinv hL hsL hsT hM hsteps
    rw [node, Bool.and_eq_true] at h
    obtain ⟨hc, he⟩ := h
    obtain ⟨l, b, hz⟩ := block hy
    have hst : steps (0 + 3) y = rise y + steps 2 (next y) := rfl
    by_cases hov : N + 1 ≤ L + rise y
    · have hd : 2 ^ (N + 1 - L) ∣ y + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) b.div
      have e := rise_overflow (isInv_pow hJ s) hPw hinv hL hd hx
      have hc' : candOK r N T (negMod (Q * J ^ s) (N + 1)) = true := hc
      rw [← e] at hc'
      exact candOK_sound hr ho hx hc'
    · have hk1 := b.up
      have hkT : s + rise y < T := by omega
      have hcell := every_at he (i := rise y - 1) (lt_of_lt_of_le (by omega) (le_riseMax (k := rise y) (by omega) (by omega)))
      have ek : Nat.add (rise y - 1) 1 = rise y := by show rise y - 1 + 1 = rise y; omega
      rw [ek] at hcell
      unfold riseCell at hcell
      obtain ⟨_, _, hkM⟩ := block_bounds b hz hM
      have hg : Nat.ble (Nat.shiftLeft 1 (rise y)) M = true := by
        apply Nat.ble_eq_true_of_le
        show 1 <<< rise y ≤ M
        rwa [Nat.one_shiftLeft]
      rw [hg] at hcell
      have hlast : Nat.beq 0 0 = true := rfl
      rw [hlast] at hcell
      simp only [Bool.not_true, Bool.false_or, cond_true] at hcell
      exact lastBlock_sound hr hW hPw hJ htab hcell ho hx hinv hsL hTN hM b hz (by omega) hkT
        (by rw [hsteps, hst]; omega)
  | succ d ih =>
    intro s L Q M x y h ho hx hy hinv hL hsL hsT hM hsteps
    rw [node, Bool.and_eq_true] at h
    obtain ⟨hc, he⟩ := h
    obtain ⟨l, b, hz⟩ := block hy
    have hst : steps (d + 1 + 3) y = rise y + steps (d + 3) (next y) := rfl
    by_cases hov : N + 1 ≤ L + rise y
    · have hd : 2 ^ (N + 1 - L) ∣ y + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) b.div
      have e := rise_overflow (isInv_pow hJ s) hPw hinv hL hd hx
      have hc' : candOK r N T (negMod (Q * J ^ s) (N + 1)) = true := hc
      rw [← e] at hc'
      exact candOK_sound hr ho hx hc'
    · have hk1 := b.up
      have hkT : s + rise y < T := by omega
      have hcell := every_at he (i := rise y - 1) (lt_of_lt_of_le (by omega) (le_riseMax (k := rise y) (by omega) (by omega)))
      have ek : Nat.add (rise y - 1) 1 = rise y := by show rise y - 1 + 1 = rise y; omega
      rw [ek] at hcell
      unfold riseCell at hcell
      obtain ⟨hpos, hzM, hkM⟩ := block_bounds b hz hM
      have hg : Nat.ble (Nat.shiftLeft 1 (rise y)) M = true := by
        apply Nat.ble_eq_true_of_le
        show 1 <<< rise y ≤ M
        rwa [Nat.one_shiftLeft]
      rw [hg] at hcell
      have hlast : Nat.beq (d + 1) 0 = false := rfl
      rw [hlast] at hcell
      simp only [Bool.not_true, Bool.false_or, cond_false, valB_eq, Bool.and_eq_true, Nat.add_eq, Nat.mul_eq,
        Nat.sub_eq, Nat.pow_eq] at hcell
      obtain ⟨hcf, hef⟩ := hcell
      obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by have := b.down; omega⟩
      by_cases hl : N + 1 ≤ L + rise y + (l0 + 1)
      · have e := fall_overflow (isInv_pow hJ (s + rise y)) hPw hinv b hl hx
        rw [fallCand_eq, ← e] at hcf
        exact candOK_sound hr ho hx hcf
      · have hb := every_at hef (i := l0) (by omega)
        rw [posOK_of_le (by simpa [Nat.add_assoc] using hpos)] at hb
        simp only [Bool.not_true, Bool.false_or] at hb
        rw [nextQ_eq] at hb
        have hinv2 := hinv.block b
        refine ih (s + rise y) (L + rise y + l0 + 1) _ _ x (next y) hb ho hx hz hinv2 (by omega) (by omega) hkT ?_ ?_
        · rw [nextM_eq]; simpa [Nat.add_assoc] using hzM
        · rw [hsteps, hst]; omega

/-! ## The whole search, the table check, and splitting the search into regions -/

/-- A search that passes at the root bounds every start. -/
theorem cap_of_node {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} (hi : r = i + 2) (hi1 : 1 ≤ i) (hW : W = N + 3)
    (hPw : N + 1 ≤ Pw) (hJ : 3 * J % 2 ^ Pw = 1) (hTN : N < T) (htab : ∀ s, s < T → TabOK N T i W J tab s)
    (h : node r N T i W Pw J tab i 0 0 0 (2 ^ N) = true) :
    ∀ x : ℕ, x % 2 = 1 → x < 2 ^ N → steps r x ≤ T - 1 := by
  intro x ho hx
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  have hsteps : steps r x = 0 + steps (d + 3) x := by rw [hi, Nat.zero_add]
  exact node_sound (by omega) hW hPw hJ hTN htab d 0 0 0 (2 ^ N) x x h ho (by omega) ho
    (by unfold Inv; simp) (Nat.zero_le _) (Nat.le_refl _) (by omega) (by omega) hsteps

/-- The table check for one value of `s`, for the kernel. -/
def tabCheck (N T i W J : ℕ) (tab : ℕ → ℕ) (s : ℕ) : Bool :=
  decide ((tailKeys N T i J s).length < 2 ^ 32) &&
    Nat.beq (tab s) ((tailKeys N T i J s).length + 2 ^ 32 * pack (2 ^ W) (tailKeys N T i J s))

theorem tabOK_of_check {N T i W J s : ℕ} {tab : ℕ → ℕ} (h : tabCheck N T i W J tab s = true) :
    TabOK N T i W J tab s := by
  unfold tabCheck at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem every_of_forall {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ i, i < n → f i = true) → every f n = true
  | 0, _ => rfl
  | n + 1, h => by
    rw [every, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), every_of_forall (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

theorem tabOK_of_every {N T i W J : ℕ} {tab : ℕ → ℕ}
    (h : every (fun s => tabCheck N T i W J tab s) T = true) : ∀ s, s < T → TabOK N T i W J tab s :=
  fun _ hs => tabOK_of_check (every_at h hs)

/-- A node passes when its candidate passes and each of its rises does. -/
theorem node_of_cells {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} {d s L Q M : ℕ}
    (hc : candOK r N T (negMod (Q * J ^ s) (N + 1)) = true)
    (hcells : ∀ k0, k0 < riseMax N T s L →
      riseCell r N T i W Pw J tab (Nat.beq d 0) (node r N T i W Pw J tab d) s L Q M (k0 + 1) = true) :
    node r N T i W Pw J tab (d + 1) s L Q M = true := by
  rw [node, Bool.and_eq_true]
  exact ⟨hc, every_of_forall hcells⟩

/-- A rise too long for the bound of the valley passes. -/
theorem cell_of_guard {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} {last : Bool} {rec : ℕ → ℕ → ℕ → ℕ → Bool}
    {s L Q M k : ℕ} (hg : Nat.ble (Nat.shiftLeft 1 k) M = false) :
    riseCell r N T i W Pw J tab last rec s L Q M k = true := by
  unfold riseCell
  rw [hg]
  rfl

theorem guard_false_mono {a b M : ℕ} (h : Nat.ble (Nat.shiftLeft 1 a) M = false) (hab : a ≤ b) :
    Nat.ble (Nat.shiftLeft 1 b) M = false := by
  have h1 : ¬ (2 ^ a ≤ M) := fun hle => by
    have hb : Nat.ble (Nat.shiftLeft 1 a) M = true := by
      apply Nat.ble_eq_true_of_le
      show 1 <<< a ≤ M
      rwa [Nat.one_shiftLeft]
    rw [h] at hb
    exact absurd hb (by decide)
  have h2 : ¬ (2 ^ b ≤ M) := fun hle => h1 (le_trans (Nat.pow_le_pow_right (by decide) hab) hle)
  cases hb : Nat.ble (Nat.shiftLeft 1 b) M with
  | false => rfl
  | true =>
    have := Nat.le_of_ble_eq_true hb
    have h3 : 2 ^ b ≤ M := by
      have e : Nat.shiftLeft 1 b = 2 ^ b := Nat.one_shiftLeft b
      rwa [e] at this
    exact absurd h3 h2

theorem posOK_false_mono {k a b M3 : ℕ} (h : posOK k a M3 = false) (hab : a ≤ b) : posOK k b M3 = false := by
  unfold posOK at h ⊢
  exact guard_false_mono (a := k + a + 1) (b := k + b + 1) h (by omega)

/-- A rise that is not the last of the prefix passes when its candidate passes and each fall does. -/
theorem cell_split {r N T i W Pw J : ℕ} {tab : ℕ → ℕ} {rec : ℕ → ℕ → ℕ → ℕ → Bool} {s L Q M k : ℕ}
    (hc : candOK r N T (fallCand N (L + k) (3 ^ k * Q) (J ^ (s + k))) = true)
    (hf : ∀ l0, l0 < N - (L + k) → posOK k l0 (3 ^ k * M) = false ∨
      rec (s + k) (L + k + l0 + 1) (nextQ (3 ^ k * Q) (L + k) l0) (nextM (3 ^ k * M) k l0) = true) :
    riseCell r N T i W Pw J tab false rec s L Q M k = true := by
  unfold riseCell
  simp only [valB_eq, cond_false, Bool.or_eq_true, Bool.and_eq_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq]
  right
  refine ⟨hc, every_of_forall fun l0 hl => ?_⟩
  rcases hf l0 hl with h | h
  · rw [h]; rfl
  · rw [h]; exact Bool.or_true _

end Collatz.RiseSearch
