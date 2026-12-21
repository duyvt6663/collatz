import Relaunch.Blocks

/-! Finite counterexamples to early bounds on rounded lists.
    The pair C,W below denotes the two powers in the order
    C=3^(a+2b), W=2^(a+3b). -/
namespace Collatz.RestartStudy.Packet

/-- Both roundings in the necessary test for being a predecessor. -/
def Rounded (x y C W : ℕ) :=
  W*(y-1)/C+1=x ∧ (W*y+(C-1))/C=x

theorem grid_round {x y C W Q R t : ℕ}
    (pos : 0<Q) (lt : R<Q) (s : 0<t)
    (low : 0<W) (le : W≤C)
    (hx : Q*x=R+W*t) (hy : Q*y=R+C*t) :
    Rounded x y C W := by
  have p : 1≤x := by
    by_contra! b
    rw [show x=0 by omega,mul_zero] at hx
    have := Nat.mul_pos low s
    omega
  have h : 1≤y := by
    by_contra! b
    rw [show y=0 by omega,mul_zero] at hy
    have := Nat.mul_pos (low.trans_le le) s
    omega
  have e : Q*(C*x)+W*R=Q*(W*y)+C*R := by
    rw [mul_left_comm Q C,mul_left_comm Q W,hx,hy]
    ring
  have upper : W*y≤C*x := by
    have := Nat.mul_le_mul_right R le
    exact Nat.le_of_mul_le_mul_left (by omega) pos
  have lower : C*(x-1)≤W*(y-1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have u := Nat.mul_le_mul_left (C-W) lt.le
    rw [Nat.sub_mul,Nat.sub_mul] at u
    have s1 := Nat.mul_le_mul_right R le
    have s2 := Nat.mul_le_mul_right Q le
    have a : Q*(C*x)=Q*(C*(x-1))+C*Q := by
      rw [←mul_assoc,←mul_assoc,Nat.mul_comm C Q,←Nat.mul_succ,
        show (x-1).succ=x by omega]
    have b : Q*(W*y)=Q*(W*(y-1))+W*Q := by
      rw [←mul_assoc,←mul_assoc,Nat.mul_comm W Q,←Nat.mul_succ,
        show (y-1).succ=y by omega]
    omega
  have cp : 0<C := by omega
  have f (a b : ℕ) (l : a<C*b) : a/C<b :=
    (Nat.div_lt_iff_lt_mul cp).mpr (by rwa [Nat.mul_comm b])
  have g (a b : ℕ) (l : C*b≤a) : b≤a/C :=
    (Nat.le_div_iff_mul_le cp).mpr (by rwa [Nat.mul_comm b])
  have rem : C*x=C*(x-1)+C := by rw [←Nat.mul_succ,show (x-1).succ=x by omega]
  have sub : W*y=W*(y-1)+W := by rw [←Nat.mul_succ,show (y-1).succ=y by omega]
  constructor
  · have l := g _ _ lower
    have r := f (W*(y-1)) x (by omega)
    omega
  · have l := g (W*y+(C-1)) x (by omega)
    have r := f (W*y+(C-1)) (x+1) (by rw [Nat.mul_succ];omega)
    omega

/-- One congruence on the two powers gives a rounded list entry
    completing the entire prescribed number of blocks. -/
theorem grid_entry {Q g h y C W s : ℕ} (unit : Nat.Coprime 2 Q)
    (base : Q=9*g+2^h) (delta : 3^h=g+2^h)
    (p : 0<s) (low : 0<W) (le : W≤C)
    (same : W ≡ C [MOD Q]) (r : ℕ)
    (hy : Q*y=9*g+C*((8*2^h)^r*s)) :
    ∃ x z, Q*x=9*g+W*((8*2^h)^r*s) ∧ Rounded x y C W ∧
      Plays ((h+1)*r) x z ∧ Q*z=9*g+(9*3^h)^r*(W*s) := by
  have mod := (same.mul_right ((8*2^h)^r*s)).add_left (9*g)
  rw [←hy] at mod
  obtain ⟨x,hx⟩ := (mod.dvd_iff (dvd_refl Q)).mpr (dvd_mul_right _ _)
  have e := hx.symm
  have lt : 9*g < Q := by have := Nat.two_pow_pos h;omega
  refine ⟨x,?_⟩
  obtain ⟨z,a,b⟩ := play_repeated unit base delta (Nat.mul_pos low p) r
    (by rw [mul_left_comm ((8*2^h)^r) W]; exact e : Q*x=9*g+(8*2^h)^r*(W*s))
  exact ⟨z,e,grid_round (by omega) lt (by positivity) low le e hy,a,b⟩

theorem grid_reaches {Q g h y x s : ℕ} (unit : Nat.Coprime 2 Q)
    (base : Q=9*g+2^h) (delta : 3^h=g+2^h)
    (p : 0<s) (r : ℕ)
    (hx : Q*x=9*g+(8*2^h)^r*s) (hy : Q*y=9*g+(9*3^h)^r*s) :
    Plays ((h+1)*r) x y := by
  obtain ⟨z,ok,e⟩ := play_repeated unit base delta p r hx
  have pos : 0<Q := by have := Nat.two_pow_pos h;omega
  rwa [Nat.mul_left_cancel pos (e.trans hy.symm)] at ok

end Collatz.RestartStudy.Packet
