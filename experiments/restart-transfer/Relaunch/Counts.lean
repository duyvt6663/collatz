import Relaunch.Bands
import Relaunch.WeightedWords

/-! Finite counts in ordinary arithmetic progressions.
    A dyadic block has a uniform upper bound and an obstruction
    to using too few steps, independent of its location. -/
namespace Collatz.RestartStudy.Packet
open Finset

def Lasts (n x : ℕ) := ∀ i<n, Allowed (nextU^[i] x)

theorem lasts_succ (n x : ℕ) : Lasts (n+1) x ↔ Allowed x ∧ Lasts n (nextU x) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun i l => ?_⟩
    rw [←Function.iterate_succ_apply]
    exact h _ (by omega)
  · rintro ⟨a,h⟩ (_|i) l
    · exact a
    · rw [Function.iterate_succ_apply]
      exact h i (by omega)

noncomputable def accepted (n x s r : ℕ) : Finset ℕ := by
  classical
  exact (range r).filter (fun t => Lasts n (x+s*t))

theorem mem_accepted {n x s r t : ℕ} :
    t ∈ accepted n x s r ↔ t<r ∧ Lasts n (x+s*t) := by
  classical
  simp [accepted]

theorem accepted_mono {n x s r R : ℕ} (l : r≤R) :
    (accepted n x s r).card ≤ (accepted n x s R).card := by
  apply card_le_card
  intro t ht
  obtain ⟨b,h⟩ := mem_accepted.mp ht
  exact mem_accepted.mpr ⟨by omega,h⟩

private theorem strides {s : ℕ} (h : s*s%8=1) :
    s%2=1 ∧ (3*s)*(3*s)%8=1 ∧ (9*s)*(9*s)%8=1 := by
  have g : s*s%2=1 := by omega
  rw [Nat.mul_mod] at g
  have a : s%2=1 := by by_contra! bad;rw [show s%2=0 by omega] at g;omega
  refine ⟨a,?_,?_⟩
  · rw [show 3*s*(3*s)=9*(s*s) by ring];omega
  · rw [show 9*s*(9*s)=81*(s*s) by ring];omega

theorem count_split (n x s r : ℕ) (unit : s*s%8=1) :
    let a := (x+1)%2
    let b := (8-x*s%8)%8
    (accepted (n+1) x s r).card =
      (accepted n ((3*(x+s*a)-1)/2) (3*s) ((r+1-a)/2)).card +
      (accepted n (9*(x+s*b)/8) (9*s) ((r+7-b)/8)).card := by
  let a := (x+1)%2
  let b := (8-x*s%8)%8
  let U := accepted n ((3*(x+s*a)-1)/2) (3*s) ((r+1-a)/2)
  let V := accepted n (9*(x+s*b)/8) (9*s) ((r+7-b)/8)
  have odd := (strides unit).1
  have pa (t : ℕ) : (x+s*t)%2=1 ↔ t%2=a := by
    rw [Nat.add_mod,Nat.mul_mod s,odd,one_mul]
    unfold a
    omega
  have pb (t : ℕ) : (x+s*t)%8=0 ↔ t%8=b := by
    have m : ((x+s*t)*s)%8=(x*s%8+t%8)%8 := by
      rw [show (x+s*t)*s=x*s+s*s*t by ring,Nat.add_mod,Nat.mul_mod (s*s),unit,one_mul,
        Nat.mod_mod]
    unfold b
    constructor
    · intro z
      rw [Nat.mul_mod (x+s*t),z] at m
      omega
    · intro z
      have h : ((x+s*t)*s)%8=0 := by omega
      have q := congrArg (fun i => (i*s)%8) h
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod _ (s*s),unit,mul_one,Nat.mod_mod] at q
      omega
  have A (i : ℕ) : (a+2*i) ∈ accepted (n+1) x s r ↔ i ∈ U := by
    have e := (pa (a+2*i)).mpr (by unfold a;omega)
    have f : nextU (x+s*(a+2*i)) = (3*(x+s*a)-1)/2+3*s*i := by
      rw [nextU,if_pos e]
      have p : (x+s*a)%2=1 := (pa a).mpr (by unfold a;omega)
      rw [show x+s*(a+2*i)=x+s*a+2*(s*i) by ring,mul_assoc 3 s i]
      omega
    unfold U
    rw [mem_accepted,mem_accepted,lasts_succ,f]
    have h : Allowed (x+s*(a+2*i)) := Or.inl e
    rw [and_iff_right h]
    exact and_congr_left' (by unfold a;omega)
  have B (i : ℕ) : (b+8*i) ∈ accepted (n+1) x s r ↔ i ∈ V := by
    have e := (pb (b+8*i)).mpr (by unfold b;omega)
    have f : nextU (x+s*(b+8*i)) = 9*(x+s*b)/8+9*s*i := by
      rw [nextU,if_neg (by omega),show x+s*(b+8*i)=x+s*b+8*(s*i) by ring,mul_assoc 9 s i]
      omega
    unfold V
    rw [mem_accepted,mem_accepted,lasts_succ,f]
    have h : Allowed (x+s*(b+8*i)) := Or.inr e
    rw [and_iff_right h]
    exact and_congr_left' (by unfold b;omega)
  have eq : accepted (n+1) x s r =
      U.image (fun i => a+2*i) ∪ V.image (fun i => b+8*i) := by
    ext t
    rw [mem_union,mem_image,mem_image]
    constructor
    · intro h
      rcases ((lasts_succ _ _).mp (mem_accepted.mp h).2).1 with o|o
      · have z : a+2*(t/2)=t := by have := (pa t).mp o;omega
        exact Or.inl ⟨_,(A _).mp (by rwa [z]),z⟩
      · have z : b+8*(t/8)=t := by have := (pb t).mp o;omega
        exact Or.inr ⟨_,(B _).mp (by rwa [z]),z⟩
    · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
      · exact (A i).mpr h
      · exact (B i).mpr h
  have dis : Disjoint (U.image (fun i => a+2*i)) (V.image (fun i => b+8*i)) := by
    apply disjoint_left.mpr
    intro t v w
    obtain ⟨i,_,ei⟩ := mem_image.mp v
    obtain ⟨j,_,ej⟩ := mem_image.mp w
    have u := (pa t).mpr (by unfold a at *;omega)
    have l := (pb t).mpr (by unfold b at *;omega)
    omega
  rw [eq,card_union_of_disjoint dis,
    card_image_of_injective _ (by intro i j h;dsimp at h;omega),
    card_image_of_injective _ (by intro i j h;dsimp at h;omega)]

theorem dyadic_upper (d n x s : ℕ) (unit : s*s%8=1) (le : d≤n) :
    (accepted n x s (2^d)).card ≤ Weighted.cuts 2 d := by
  induction d using Nat.strong_induction_on generalizing n x s with
  | h d ih =>
    cases d with
    | zero =>
      have h : accepted n x s (2^0) ⊆ range 1 := by
        intro t ht
        exact mem_range.mpr (mem_accepted.mp ht).1
      exact (card_le_card h).trans (by simp [Weighted.cuts])
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        have av : (2^(d+1)+1-(x+1)%2)/2 = 2^d := by rw [pow_succ];omega
        have bv : (2^(d+1)+7-(8-x*s%8)%8)/8 ≤ 2^(d-2) := by
          have u := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤d-2+3 by omega)
          rw [pow_add 2 (d-2) 3] at u
          norm_num at u
          omega
        rw [count_split n x s _ unit,Weighted.cuts]
        rw [av]
        exact Nat.add_le_add (ih d (by omega) n _ _ (strides unit).2.1 (by omega))
          ((accepted_mono bv).trans (ih (d-2) (by omega) n _ _ (strides unit).2.2 (by omega)))

/-- The contribution of words with at most k even rows in a block
    of size 2^(n+2k). Longer binary words may add further starts. -/
def guaranteed : ℕ → ℕ → ℕ
  | 0, k => 2^(2*k)
  | _+1, 0 => 1
  | n+1, k+1 => guaranteed n (k+1) + guaranteed n k

theorem dyadic_lower (n k x s : ℕ) (unit : s*s%8=1) :
    guaranteed n k ≤ (accepted n x s (2^(n+2*k))).card := by
  induction n generalizing k x s with
  | zero =>
    have eq : accepted 0 x s (2^(0+2*k))=range (2^(2*k)) := by
      ext t
      simp [mem_accepted,Lasts]
    rw [eq,card_range,guaranteed]
  | succ n ih =>
    have av : (2^(n+1+2*k)+1-(x+1)%2)/2=2^(n+2*k) := by
      rw [show n+1+2*k=n+2*k+1 by omega,pow_succ];omega
    rw [count_split n x s _ unit]
    rw [av]
    cases k with
    | zero =>
      have e : guaranteed n 0=1 := by cases n <;> simp [guaranteed]
      rw [guaranteed,←e]
      exact (ih 0 _ _ (strides unit).2.1).trans (Nat.le_add_right _ _)
    | succ k =>
      have bv : (2^(n+1+2*(k+1))+7-(8-x*s%8)%8)/8=2^(n+2*k) := by
        rw [show n+1+2*(k+1)=n+2*k+3 by omega,pow_add]
        norm_num
        omega
      rw [bv,guaranteed]
      exact Nat.add_le_add (ih _ _ _ (strides unit).2.1) (ih _ _ _ (strides unit).2.2)

theorem guaranteed_one (n : ℕ) : guaranteed n 1=n+4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : guaranteed n 0=1 := by cases n <;> simp [guaranteed]
    rw [guaranteed,e,ih]

/-- Strip the compulsory first odd row in the class 9 modulo 18. -/
theorem return_count (n t r : ℕ) :
    accepted (n+1) (9+18*t) 18 r = accepted n (13+27*t) 27 r := by
  ext i
  have a : Allowed (9+18*t+18*i) := Or.inl (by omega)
  have e : nextU (9+18*t+18*i) = 13+27*t+27*i := by
    rw [nextU,if_pos (by omega)]
    omega
  rw [mem_accepted,mem_accepted,lasts_succ,and_iff_right a,e]

theorem return_upper (d n t r : ℕ) (le : d≤n) (cap : r≤2^d) :
    (accepted (n+1) (9+18*t) 18 r).card ≤ Weighted.cuts 2 d := by
  rw [return_count]
  exact (accepted_mono cap).trans (dyadic_upper _ _ _ _ (by decide) le)

theorem return_lower (n k t r : ℕ) (room : 2^(n+2*k)≤r) :
    guaranteed n k ≤ (accepted (n+1) (9+18*t) 18 r).card := by
  rw [return_count]
  exact (dyadic_lower _ _ _ _ (by decide : 27*27%8=1)).trans (accepted_mono room)

theorem early_obstruction (n t r : ℕ) (room : 2^(n+2)≤r) :
    n+4 ≤ (accepted (n+1) (9+18*t) 18 r).card := by
  rw [←guaranteed_one n]
  exact return_lower n 1 t r room

end Collatz.RestartStudy.Packet
