import Relaunch.WeightedWords

/-! Matching at t with windows measured by powers of two ahead
    and powers of three behind. Date zero here is the input u. -/
namespace Collatz.RestartStudy.Weighted

def point (u a : ℕ) : ℕ := nextU^[a] u
def ahead (u a : ℕ) (j : ℕ) : Bool := decide (point u (a+j)%2=1)
def behind (u a : ℕ) (j : ℕ) : Bool := decide (point u (a-(j+1))%2=1)

def Legal (u N : ℕ) : Prop := ∀ i<N, Allowed (point u i)

theorem point_strict {u N a b : ℕ} (s : Legal u N) (p : 2≤u)
    (lt : a<b) (r : b≤N) : point u a<point u b := by
  have step (i : ℕ) (l : i<N) (v : 2≤point u i) : point u i<point u (i+1) := by
    have g := s i l
    unfold Allowed point at g
    unfold point at v ⊢
    rw [Function.iterate_succ_apply',nextU]
    split <;> omega
  have lower (i : ℕ) (l : i≤N) : 2≤point u i := by
    induction i with
    | zero => exact p
    | succ i ih =>
      have g := ih (by omega)
      exact g.trans (step i l g).le
  induction b, lt using Nat.le_induction with
  | base => exact step a r (lower a (by omega))
  | succ i _ ih => exact (ih (by omega)).trans (step i r (lower i (by omega)))

private theorem difference {u N a b : ℕ} (s : Legal u N) (la : a<N) (lb : b<N)
    (e : ahead u a 0=ahead u b 0) :
    2^weight 2 (ahead u a 0)*(point u (b+1)-point u (a+1))=
    3^weight 1 (ahead u a 0)*(point u b-point u a) := by
  have x := s a la
  have y := s b lb
  unfold ahead point weight at *
  unfold Allowed at x y
  simp only [Nat.add_zero,Function.iterate_succ_apply',nextU] at e ⊢
  by_cases i : nextU^[a] u%2=1 <;> by_cases j : nextU^[b] u%2=1 <;>
    simp [i,j] at e ⊢ <;> omega

private theorem fwd_dvd {u N : ℕ} (s : Legal u N) (k a b : ℕ)
    (la : a+k≤N) (lb : b+k≤N)
    (e : ∀ j<k, ahead u a j=ahead u b j) :
    2^costOf 2 (ahead u a) k ∣ point u b-point u a := by
  induction k generalizing a b with
  | zero => simp [costOf]
  | succ k ih =>
    have t (i : ℕ) : tail (ahead u i)=ahead u (i+1) := by
      funext j; unfold tail ahead;rw [show i+(j+1)=i+1+j by omega]
    have d := difference s (by omega) (by omega) (e 0 (by omega))
    apply ((show Nat.Coprime 2 3 by decide).pow _ (weight 1 (ahead u a 0))).dvd_of_dvd_mul_left
    rw [←d,costOf,pow_add]
    apply Nat.mul_dvd_mul_left
    rw [t]
    apply ih _ _ (by omega) (by omega)
    intro j g
    rw [←t,←t]
    exact e _ (by omega : j+1<k+1)

private theorem back_dvd {u N : ℕ} (s : Legal u N) (k a b : ℕ)
    (la : a≤N) (lb : b≤N) (ha : k≤a) (hb : k≤b) (e : ∀ j<k, behind u a j=behind u b j) :
    3^costOf 1 (behind u a) k ∣ point u b-point u a := by
  induction k generalizing a b with
  | zero => simp [costOf]
  | succ k ih =>
    have t (i : ℕ) : tail (behind u i)=behind u (i-1) := by
      funext j;unfold tail behind;rw [show i-(j+1+1)=i-1-(j+1) by omega]
    have d := difference (a:=a-1) (b:=b-1) s (by omega) (by omega) (e 0 (by omega))
    rw [show a-1+1=a by omega,show b-1+1=b by omega] at d
    apply ((show Nat.Coprime 3 2 by decide).pow _ (weight 2 (ahead u (a-1) 0))).dvd_of_dvd_mul_left
    rw [d,costOf,pow_add]
    change 3^weight 1 (ahead u (a-1) 0)*_ ∣ _
    apply Nat.mul_dvd_mul_left
    rw [t]
    apply ih _ _ (by omega) (by omega) (by omega) (by omega)
    intro j g
    rw [←t,←t]
    exact e _ (by omega : j+1<k+1)

theorem Match.twos {u N h a b : ℕ} (m : Match 2 h (ahead u a) (ahead u b))
    (s : Legal u N) (la : a+h≤N) (lb : b+h≤N) : 2^h ∣ point u b-point u a := by
  obtain ⟨k,_,e,lo,_⟩ := m
  exact (Nat.pow_dvd_pow 2 lo).trans (fwd_dvd s k a b (by omega) (by omega) e)

theorem Match.threes {u N r a b : ℕ} (m : Match 1 r (behind u a) (behind u b))
    (s : Legal u N) (la : a≤N) (lb : b≤N) (ha : r≤a) (hb : r≤b) : 3^r ∣ point u b-point u a := by
  obtain ⟨k,_,e,lo,_⟩ := m
  exact (Nat.pow_dvd_pow 3 lo).trans (back_dvd s k a b la lb (by omega) (by omega) e)

end Collatz.RestartStudy.Weighted
