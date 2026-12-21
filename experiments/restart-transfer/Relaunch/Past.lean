import Relaunch.Blocks

/-! Prescribe a history and an exact stopping time in a short slab.
    Lists here are in backward order, true for A, false for B. -/
namespace Collatz.RestartStudy.Packet

def HasPast : List Bool → ℕ → Prop
  | [], _ => True
  | a::l, y => ∃ x, Allowed x ∧ decide (x%2=1)=a ∧ nextU x=y ∧ HasPast l x

def trits : List Bool → ℕ
  | [] => 0
  | a::l => trits l + if a then 1 else 2

theorem HasPast.play {l : List Bool} {y : ℕ} (h : HasPast l y) :
    ∃ x, Plays l.length x y := by
  induction l generalizing y with
  | nil => exact ⟨y,⟨by simp [Lasts],rfl⟩⟩
  | cons a l ih =>
    obtain ⟨v,b,_,rfl,g⟩ := h
    obtain ⟨x,hx⟩ := ih g
    have s : Plays 1 v (nextU v) :=
      ⟨(lasts_succ _ _).mpr ⟨b,by intro i li;omega⟩,rfl⟩
    exact ⟨x,hx.append s⟩

private theorem cancel (m f a b : ℕ) (p : 0<m) (g : 0<f)
    (h : f*a ≡ f*b [MOD m*f]) : a ≡ b [MOD m] := by
  have e := Nat.ModEq.cancel_left_div_gcd (Nat.mul_pos p g) h
  rwa [Nat.gcd_eq_right (dvd_mul_left _ _),Nat.mul_div_cancel _ g] at e

theorem past_class (l : List Bool) :
    ∃ r, ∀ y, y ≡ r [MOD 3^trits l] → HasPast l y := by
  induction l with
  | nil => exact ⟨0,fun _ _ => trivial⟩
  | cons a l ih =>
    obtain ⟨r,h⟩ := ih
    let m := 3^trits l
    have pos : 0<m := by unfold m;positivity
    have cop : Nat.Coprime m 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    cases a
    · have co : Nat.Coprime m 8 := cop.pow_right 3
      obtain ⟨v,mod,ev⟩ := Nat.chineseRemainder co r 0
      have e : 9*v=8*(9*v/8) := by unfold Nat.ModEq at ev;omega
      refine ⟨9*v/8,fun y z => ?_⟩
      rw [trits,pow_add] at z
      change y ≡ 9*v/8 [MOD m*9] at z
      have a := z.mul_left 8
      rw [←e] at a
      have t : 9 ∣ 8*y := (a.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_right _ _)
      obtain ⟨x,f⟩ := t
      rw [f] at a
      have b : x%8=0 := by omega
      refine ⟨x,Or.inr b,decide_eq_false (by omega),?_,h x
        ((cancel m 9 x v pos (by decide) a).trans mod)⟩
      rw [nextU,if_neg (by omega)];omega
    · obtain ⟨v,mod,odd⟩ := Nat.chineseRemainder cop r 1
      have e : 3*v=2*((3*v-1)/2)+1 := by unfold Nat.ModEq at odd;omega
      refine ⟨(3*v-1)/2,fun y z => ?_⟩
      rw [trits,pow_add] at z
      change y ≡ (3*v-1)/2 [MOD m*3] at z
      have a := (z.mul_left 2).add_right 1
      rw [←e] at a
      have t : 3 ∣ 2*y+1 := (a.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_right _ _)
      obtain ⟨x,f⟩ := t
      rw [f] at a
      have b : x%2=1 := by omega
      refine ⟨x,Or.inl b,decide_eq_true b,?_,h x
        ((cancel m 3 x v pos (by decide) a).trans mod)⟩
      rw [nextU,if_pos b];omega

theorem exact_stop (n : ℕ) {y : ℕ}
    (m : y ≡ 1+2^n*(3^n%4) [MOD 2^(n+2)]) :
    Lasts n y ∧ ¬Lasts (n+1) y := by
  have odd : 3^n%4=1 ∨ 3^n%4=3 := by
    clear m
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  have low : 1+2^n*(3^n%4)<2^(n+2) := by
    by_cases z : n=0
    · rw [z];decide
    have p : 2≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n by omega)
    rw [pow_add]
    rcases odd with a|a <;> rw [a] <;> norm_num <;> omega
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt low] at m
  have e := Nat.mod_add_div y (2^(n+2))
  rw [m] at e
  let t := 3^n%4 + 4*(y/2^(n+2))
  have f : 1*y=1+2^n*t := by
    rw [one_mul]
    exact e.symm.trans (by unfold t;ring)
  obtain ⟨z,g,a⟩ := play_odd (by decide : Nat.Coprime 2 1) f
  have b : t%4=3^n%4 := by unfold t;omega
  have c : 3^n*t%4=1 := by rw [Nat.mul_mod,b];rcases odd with u|u <;> rw [u]
  refine ⟨g.1,fun ok => ?_⟩
  have w := ok n (by omega)
  rw [g.2] at w
  unfold Allowed at w
  omega

/-- Any interval of the indicated size supports a prescribed finite
    history followed by exactly n legal rows. -/
theorem prescribe (l : List Bool) (n lo : ℕ) :
    ∃ y, lo≤y ∧ y<lo + 3^trits l*2^(n+2) ∧
      HasPast l y ∧ Lasts n y ∧ ¬Lasts (n+1) y := by
  obtain ⟨r,h⟩ := past_class l
  let u := 3^trits l
  let v := 2^(n+2)
  have co : Nat.Coprime u v := (by decide : Nat.Coprime 3 2).pow _ _
  obtain ⟨z,a,b⟩ := Nat.chineseRemainder co r (1+2^n*(3^n%4))
  let M := u*v
  have pos : 0<M := by unfold M u v; positivity
  let w := z%M
  let y := if lo%M≤w then M*(lo/M)+w else M*(lo/M+1)+w
  have t : y ≡ z [MOD M] := by
    unfold y
    split <;> exact Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq _ _)
  have bounds : lo≤y ∧ y<lo+M := by
    have e := Nat.mod_add_div lo M
    have l := Nat.mod_lt lo pos
    have g : w<M := Nat.mod_lt _ pos
    unfold y
    split
    · omega
    · rw [Nat.mul_add,mul_one];omega
  exact ⟨y,bounds.1,bounds.2,h y ((t.of_dvd (dvd_mul_right u v)).trans a),
    exact_stop n ((t.of_dvd (dvd_mul_left v u)).trans b)⟩

end Collatz.RestartStudy.Packet
