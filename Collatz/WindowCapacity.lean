import Collatz.WindowPrice

namespace Collatz.Cycles.Window
open Finset

/-- Number the slots in complete triples by the nonzero residue mod 3.
In the last incomplete triple use the position, so a singleton counts once. -/
lemma progression {s : Finset ℕ} {x : ℕ → ℕ} {a m : ℕ}
    (hu : ∀ i ∈ s, x i % 3 ≠ 0) (hi : Set.InjOn x ↑s)
    (ha : a % 3 ≠ 0) (b : ℕ)
    (hs : ∀ i ∈ s, ∃ k < m, x i = b + a*k) : s.card ≤ m - m/3 := by
  classical
  choose! k hk he using hs
  let f := fun i => k i / 3 * 2 + if k i / 3 = m / 3 then k i % 3 else x i % 3 - 1
  have hf : Set.InjOn f ↑s := by
    intro i h j h' e
    have h1 := hk i h
    have h2 := hk j h'
    have u := hu i h
    have v := hu j h'
    unfold f at e
    apply hi h h'
    have eq : k i = k j := by
      by_contra ne
      have hh : x i % 3 = x j % 3 ∧ k i / 3 = k j / 3 := by split_ifs at e <;> omega
      have hh' := hh.1
      rw [he i h, he j h', Nat.add_mod, Nat.add_mod b (a*k j),
        Nat.mul_mod, Nat.mul_mod a (k j)] at hh'
      rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with h3 | h3 <;> rw [h3] at hh' <;> omega
    rw [he i h, he j h', eq]
  rw [← card_image_of_injOn hf]
  refine card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h) |>.trans
    (card_range (m - m/3)).le
  intro y hy
  obtain ⟨i,h,rfl⟩ := mem_image.mp hy
  have := hk i h
  simp only [id, mem_coe, mem_range, f]
  split_ifs <;> omega

variable (G : Row)

def turns (z j : ℕ) := (z+j*G.num)/G.den
def pos (z j : ℕ) := (z+j*G.num)%G.den
def good (N z w : ℕ) : Prop :=
  z < w ∧ w ≤ G.den ∧ ∀ j ≤ N, pos G z j + (w-z) ≤ G.den

variable {G} {B z w N : ℕ} (A : Path G B)

lemma rlt (i : ℕ) (hi : i < G.den) : A.r i < G.den := by
  apply mem_range.mp
  rw [← A.perm]
  exact mem_image_of_mem _ (mem_range.mpr hi)

lemma carry (G : Row) (z j : ℕ) :
    pos G z (j+1) + G.den * turns G z (j+1) = pos G z j + G.num + G.den * turns G z j ∧
    turns G z (j+1) ≤ turns G z j + 2 := by
  have h := Nat.mod_add_div (z+j*G.num) G.den
  have h' := Nat.mod_add_div (z+(j+1)*G.num) G.den
  have := Nat.mod_lt (z+j*G.num) (den_pos G : G.den > 0)
  unfold pos turns
  cases G <;> simp only [Row.den,Row.num,Window.P,Window.Q] at * <;> omega

def inside (A : Path G B) (N z w i : ℕ) := i+N < G.den ∧ z ≤ A.r i ∧ A.r i < w

lemma follow (g : good G N z w) {i : ℕ} (hi : inside A N z w i) (j : ℕ) (hj : j ≤ N) :
    A.r (i+j) = pos G z j + (A.r i-z) := by
  obtain ⟨hi,hl,hu⟩ := hi
  induction j with
  | zero =>
    have hz : z < G.den := g.1.trans_le g.2.1
    simp [pos, Nat.mod_eq_of_lt hz, Nat.add_sub_of_le hl]
  | succ j ih =>
    specialize ih (by omega)
    have hb := g.2.2 _ hj
    have hc := (carry G z j).1
    obtain ⟨a,_,_,e⟩ := A.step (i+j) (by omega)
    have := rlt A (i+j+1) (by omega)
    rw [← add_assoc]
    cases G <;> simp only [Row.den,Row.num,Window.P,Window.Q] at * <;> omega

lemma jump (g : good G N z w) {i : ℕ} (hi : inside A N z w i) (j : ℕ) (hj : j < N) :
    ∃ a : ℕ, 0 < a ∧ 2^a * A.x (i+j+1) = 3 * A.x (i+j) + 1 ∧
      A.h (i+j+1) + a + turns G z j = A.h (i+j) + turns G z (j+1) := by
  have he := hi.1
  obtain ⟨a,ha,hx,e⟩ := A.step (i+j) (by omega)
  refine ⟨a,ha,hx,?_⟩
  have h := follow A g hi (j+1) hj
  rw [← add_assoc] at h
  rw [h,follow A g hi j hj.le] at e
  have hc := (carry G z j).1
  cases G <;> simp only [Row.den,Row.num,Window.P,Window.Q] at * <;> omega

/-- Two starts with the same height word in one cell have identical
division exponents. The affine constants cancel when we subtract. -/
lemma word (g : good G N z w) {i k : ℕ} (hi : inside A N z w i) (hk : inside A N z w k)
    (j : ℕ) (hj : j ≤ N) (eq : ∀ t ≤ j, A.h (i+t) = A.h (k+t)) :
    ∃ s : ℕ, s + A.h (i+j) = A.h i + turns G z j ∧
      2^s * A.x (i+j) + 3^j * A.x k = 2^s * A.x (k+j) + 3^j * A.x i := by
  induction j with
  | zero =>
    have hz : z < G.den := g.1.trans_le g.2.1
    exact ⟨0, by simp [turns, Nat.div_eq_of_lt hz], by simp [add_comm]⟩
  | succ j ih =>
    obtain ⟨s,hs,he⟩ := ih (by omega) fun t ht => eq t (by omega)
    obtain ⟨a,_,h1,e1⟩ := jump A g hi j hj
    obtain ⟨b,_,h2,e2⟩ := jump A g hk j hj
    have eq1 := eq (j+1) le_rfl
    rw [← add_assoc, ← add_assoc] at eq1
    rw [← eq1, ← eq j (by omega)] at e2
    have : b = a := by omega
    subst b
    refine ⟨s+a, by rw [← add_assoc]; omega, ?_⟩
    rw [← add_assoc i, ← add_assoc k, pow_add, mul_assoc, h1, mul_assoc (2^s) (2^a), h2,
      pow_succ]
    linarith only [congrArg (fun z : ℕ => 3*z) he]

/-- Oddness at the far endpoint fixes one class modulo twice the
denominator. The initial power of two in the width cancels against
the same power in this stride. -/
lemma capacity (hb : 0 < B) (g : good G N z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A N z w i)
    (eq : ∀ i ∈ s, ∀ k ∈ s, ∀ t ≤ N, A.h (i+t) = A.h (k+t))
    (H : ℕ) (hH : ∀ i ∈ s, A.h (i+N) = H) :
    s.card ≤ cap G B z w (turns G z N) H := by
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨k,hk,hm⟩ := exists_min_image s A.x ne
  have lt (i) (hi : i ∈ s) : i < G.den := by have := (hs i hi).1; omega
  let f := turns G z N
  let a := A.h k + f - H
  apply progression (x := A.x) (fun i hi => A.unit i (lt i hi))
    (A.distinct.mono (show ↑s ⊆ ↑(range G.den) from fun i hi => mem_range.mpr (lt i hi)))
    (a := 2^(a+1)) _ (A.x k)
  · intro i hi
    have l := hm i hi
    obtain ⟨u,hu,he⟩ := word A g (hs k hk) (hs i hi) N le_rfl (eq k hk i hi)
    rw [hH k hk] at hu
    have ua : u = a := by unfold a f; omega
    subst u
    have od := A.odd (k+N) (hs k hk).1
    have od' := A.odd (i+N) (hs i hi).1
    have md : 3^N * A.x i ≡ 3^N * A.x k [MOD 2^(a+1)] := by
      apply Nat.ModEq.add_left_cancel (a := 2^a * A.x (k+N)) (b := 2^a * A.x (i+N))
      · rw [pow_succ]
        exact Nat.ModEq.mul_left' _ (od.trans od'.symm : A.x (k+N) ≡ A.x (i+N) [MOD 2])
      exact he ▸ Nat.ModEq.refl _
    have md' : A.x i ≡ A.x k [MOD 2^(a+1)] :=
      Nat.ModEq.cancel_left_of_coprime
        (show Nat.Coprime (2^(a+1)) (3^N) from (by decide : Nat.Coprime 2 3).pow _ _) md
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' l).mp md'.symm
    refine ⟨v, ?_, by omega⟩
    have hl := (A.band k (lt k hk)).1
    have hu' := (A.band i (lt i hi)).2
    have hh := eq k hk i hi 0 (Nat.zero_le _)
    simp only [add_zero] at hh
    rw [← hh] at hu'
    have low := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hs k hk).2.1) (dpos G).le
    have up := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hs i hi).2.2.le) (dpos G).le
    have hw := width_le G (h := A.h k) hb g.1.le g.2.1
      (show 0 < A.x k by have := A.odd k (lt k hk); omega)
      (show 0 < A.x i by have := A.odd i (lt i hi); omega) l
      (by linarith only [hl,low]) (by linarith only [hu',up])
    rw [hv] at hw
    have cancel_height : (2^(a+1)*v)*2^H = (v*2^(turns G z N+1))*2^(A.h k) := by
      rw [mul_right_comm, ← pow_add, show a+1+H = turns G z N+1+A.h k by omega, pow_add]
      ring
    have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_of_le hw)
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (show 0 < 2^(A.h k) by positivity)
    rw [← cancel_height, mul_right_comm (width G B z w + 1)]
    exact Nat.mul_le_mul_right _ hlt.le
  · exact fun h0 => (by
      have h := Nat.dvd_of_mod_eq_zero h0
      have : 3 ∣ (2:ℕ) := Nat.prime_three.dvd_of_dvd_pow h
      omega)

end Collatz.Cycles.Window
