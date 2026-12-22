import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Four consecutive rises of the shortcut map

Each rise starts odd. A run of a odd steps and l even steps sends x to y
precisely when x+1 = 2^a w and 3^a w = 1 + 2^l y for an odd w and odd y.
We use the same iteration as Collatz.MCycles.Capacity at 430e090.
-/
namespace Collatz.FourRise

def rise (n : ℕ) := padicValNat 2 (n+1)

def next (n : ℕ) :=
  let p := 3 ^ rise n * ((n+1) / 2 ^ rise n) - 1
  p / 2 ^ padicValNat 2 p

def steps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, n => rise n + steps r (next n)

def Cap (N B : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → steps 4 n ≤ B

structure Block (x y a l : ℕ) : Prop where
  up : 0 < a
  down : 0 < l
  link : 3^a * (x+1) = 2^a * (1+2^l * y)
  div : 2^a ∣ x+1

local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem factor {x : ℕ} (hx : 0 < x) :
    2 ^ padicValNat 2 x * (x / 2 ^ padicValNat 2 x) = x ∧
    x / 2 ^ padicValNat 2 x % 2 = 1 := by
  have eq := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 2) (n := x))
  refine ⟨eq, ?_⟩
  by_contra bad
  have he : 2 ∣ x / 2 ^ padicValNat 2 x := Nat.dvd_of_mod_eq_zero (by omega)
  apply (pow_succ_padicValNat_not_dvd (p := 2) hx.ne')
  rw [pow_succ]
  have hr := Nat.mul_dvd_mul (dvd_refl (2 ^ padicValNat 2 x)) he
  rwa [eq] at hr

theorem positive_val {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : 0 < padicValNat 2 x :=
  (padicValNat_dvd_iff_le (p := 2) hx.ne').mp (by simpa using Nat.dvd_of_mod_eq_zero he)

theorem block {n : ℕ} (ho : n % 2 = 1) :
    ∃ l, Block n (next n) (rise n) l ∧ next n % 2 = 1 := by
  let a := rise n
  let w := (n+1) / 2^a
  let p := 3^a*w-1
  have ha : 0 < a := positive_val (by omega) (by omega)
  have hw : 2^a*w = n+1 ∧ w%2 = 1 := factor (by omega)
  have hw' : 0 < w := Nat.pos_of_ne_zero fun z => by have e := hw.2; simp [z] at e
  have ht : 3 ≤ 3^a*w :=
    Nat.le_trans (show 3 ≤ 3^a from Nat.pow_le_pow_right (n := 3) (by decide) ha)
      (Nat.le_mul_of_pos_right _ hw')
  have hp : 0 < p := by unfold p; omega
  have hodd : 3^a*w % 2 = 1 := by rw [Nat.mul_mod, Nat.pow_mod, hw.2]; simp
  have he : p % 2 = 0 := by unfold p; omega
  have hq := factor hp
  refine ⟨padicValNat 2 p, ⟨ha, positive_val hp he, ?_, pow_padicValNat_dvd⟩, hq.2⟩
  change 3^a*(n+1) = 2^a*(1+2^padicValNat 2 p * (p/2^padicValNat 2 p))
  rw [hq.1, show 1+p = 3^a*w by unfold p; omega, ← hw.1]
  ring

/-- An inverse table at precision P. Only entries strictly below k are needed. -/
structure Inverses (P k : ℕ) (u : ℕ → ℕ) : Prop where
  small : ∀ i < k, u i < 2^P
  inv : ∀ i < k, 3^i * u i ≡ 2^i [MOD 2^P]

variable {P k N : ℕ} {u : ℕ → ℕ} {x y z v w a l c d p e q h : ℕ}

theorem Inverses.div (tab : Inverses P k u) (hk : k ≤ P) {i : ℕ} (hi : i < k) :
    2^i ∣ u i := by
  have eq := (tab.inv i hi).dvd_iff (Nat.pow_dvd_pow 2 (show i ≤ P by omega))
  exact ((show Nat.Coprime 2 3 by decide).pow i i).dvd_of_dvd_mul_left
    (eq.mpr (dvd_refl _))

theorem Inverses.first (tab : Inverses P k u) (b : Block x y a l) (ha : a < k) :
    x + 1 ≡ u a * (1+2^l*y) [MOD 2^P] := by
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow P a)
  rw [b.link, ← Nat.mul_assoc]
  exact (tab.inv a ha).symm.mul_right _

theorem Inverses.advance (tab : Inverses P k u) (b : Block y z c d)
    (hs : a+c < k) :
    u a * (y+1) ≡ u (a+c) * (1+2^d*z) [MOD 2^P] := by
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow P (a+c))
  rw [← Nat.mul_assoc (3^(a+c)) (u (a+c))]
  refine Nat.ModEq.trans ?_ ((tab.inv _ hs).symm.mul_right _)
  rw [pow_add, pow_add, show 3^a * 3^c * (u a*(y+1)) =
    (3^a*u a) * (3^c*(y+1)) by ring, b.link, Nat.mul_assoc (2^a) (2^c)]
  exact (tab.inv a (by omega)).mul_right _

/-- The lifted residue after the first odd run. -/
def one (P A : ℕ) := A + (2^P - 1)

/-- Include the first fall, initially allowing the new odd run to be arbitrarily long. -/
def low (P A l : ℕ) := one P A + 2^l * (2^P - A)

/-- Include the full second rise. -/
def base (P A S l : ℕ) := one P A + 2^l * (2^P - A + S)

/-- Including the second fall gives the left side of the search. -/
def left (P A S l f : ℕ) := base P A S l + 2^f * (2^P - S)

private theorem residue_one (P A : ℕ) : one P A + 1 ≡ A [MOD 2^P] := by
  have h : 0 < 2^P := Nat.pow_pos (by decide)
  rw [one, Nat.add_assoc, Nat.sub_add_cancel h]
  simpa only [Nat.add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2^P))).add_left A

private theorem neg_mod {r s : ℕ} (h : s ≤ r) (t : ℕ) :
    t * (r-s) + t*s ≡ 0 [MOD r] := by
  rw [← Nat.mul_add, Nat.sub_add_cancel h]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r t)

theorem Inverses.firstLow (tab : Inverses P k u) (b : Block x y a l)
    (ha : a < k) : x ≡ low P (u a) l + 2^l*(u a*(y+1)) [MOD 2^P] := by
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  have h := (residue_one P (u a)).add (neg_mod (tab.small _ ha).le (2^l))
  have h' := h.add_right (2^l*(u a*y))
  rw [show low P (u a) l + 2^l*(u a*(y+1)) + 1 =
    one P (u a) + 1 + (2^l*(2^P-u a) + 2^l*u a) + 2^l*(u a*y) by unfold low; ring]
  rw [show u a + 0 + 2^l*(u a*y) = u a * (1+2^l*y) by ring] at h'
  exact (tab.first b ha).trans h'.symm

theorem Inverses.second (tab : Inverses P k u) (b₁ : Block x y a l)
    (b₂ : Block y z c d) (hs : a+c < k) :
    x ≡ base P (u a) (u (a+c)) l + 2^(l+d)*(u (a+c)*z) [MOD 2^P] := by
  have h := (tab.firstLow b₁ (by omega)).trans
    (((tab.advance b₂ hs).mul_left (2^l)).add_left _)
  rw [show low P (u a) l + 2^l*(u (a+c) * (1+2^d*z)) =
    base P (u a) (u (a+c)) l + 2^(l+d)*(u (a+c)*z) by
      unfold low base; rw [pow_add]; ring] at h
  exact h

theorem Inverses.left (tab : Inverses P k u) (b₁ : Block x y a l)
    (b₂ : Block y z c d) (hs : a+c < k) :
    x ≡ left P (u a) (u (a+c)) l (l+d) +
      2^(l+d)*(u (a+c)*(z+1)) [MOD 2^P] := by
  have h := (neg_mod (tab.small _ hs).le (2^(l+d))).add_left
    (base P (u a) (u (a+c)) l + 2^(l+d)*(u (a+c)*z))
  rw [Nat.add_zero] at h
  refine (tab.second b₁ b₂ hs).trans (h.symm.trans ?_)
  unfold Nat.ModEq Collatz.FourRise.left
  congr 1
  ring

end Collatz.FourRise
