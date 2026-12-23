import Relaunch.MinimumRecord

/-!
Integer bounds for the correction between the parity product and the actual
state. All bounds allow arbitrarily long finite histories.
-/
namespace Collatz.RestartStudy.VisitCost
open ShortReversal RankFloor MinimumRecord

def err (n v : Nat) := 2^n * run n v - 3^odd n v * v

theorem identity (n v : Nat) : err n v + 3^odd n v*v = 2^n * run n v :=
  Nat.sub_add_cancel (odd_lower n v)

private theorem step (v : Nat) : 2*T v = 3^(v%2)*v + v%2 := by
  by_cases h : v%2 = 0
  · simp [h,T]
    omega
  have g : v%2 = 1 := by omega
  simp [g,T]
  omega

theorem next (n v : Nat) :
    err (n+1) v = 2*err n (T v) + 3^odd n (T v) * (v%2) := by
  apply Nat.add_right_cancel (m := 3^odd (n+1) v*v)
  rw [identity,run,odd,Nat.pow_add 3,Nat.pow_succ]
  symm
  calc
    _ = 2*err n (T v) + 3^odd n (T v) * (3^(v%2)*v + v%2) := by
      rw [Nat.mul_add]
      ac_rfl
    _ = 2*(err n (T v) + 3^odd n (T v)*T v) := by
      rw [←step,Nat.mul_add]
      ac_rfl
    _ = _ := by rw [identity]; ac_rfl

theorem compose (j l v : Nat) :
    err (j+l) v = 2^j*err l (run j v) + 3^odd l (run j v)*err j v := by
  apply Nat.add_right_cancel (m := 3^odd (j+l) v*v)
  rw [identity,run_add,odd_add,Nat.pow_add,Nat.pow_add]
  symm
  calc
    _ = 2^j*err l (run j v) + 3^odd l (run j v)*(err j v + 3^odd j v*v) := by
      rw [Nat.mul_add]; ac_rfl
    _ = 2^j*(err l (run j v) + 3^odd l (run j v)*run j v) := by
      rw [identity,Nat.mul_add]; ac_rfl
    _ = _ := by rw [identity]; ac_rfl

def Weak (v j : Nat) := ∀ i l, i+l = j → 3^odd l (run i v) ≤ 2^l

theorem weak_error {v j : Nat} (h : Weak v j) : err j v ≤ 2^j*j := by
  induction j generalizing v with
  | zero => simp [err,odd,run]
  | succ j ih =>
    have h1 := ih (v := T v) (fun i l e => h (i+1) l (by omega))
    have h2 : 3^odd (j+1) v ≤ 2^(j+1) := h 0 _ (Nat.zero_add _)
    rw [odd,Nat.pow_add,Nat.pow_succ] at h2
    rw [next,Nat.pow_succ,Nat.mul_add, Nat.mul_one,Nat.mul_assoc]
    have h3 : 3^odd j (T v)*(v%2) ≤ 2^j*2 := by
      by_cases hv : v%2 = 0
      · simp [hv]
      have hg : v%2 = 1 := by omega
      rw [hg,Nat.pow_one] at h2
      rw [hg,Nat.mul_one]
      omega
    have h4 := Nat.mul_le_mul_left 2 h1
    rw [Nat.mul_left_comm] at h4
    omega

set_option exponentiation.threshold 10000 in
theorem price_gap : (3*6499+1)^6309 < 2^10000*6499^6309 := by decide

set_option exponentiation.threshold 10000 in
private theorem score_power {k l : Nat} (h : 10000*k ≤ 6309*l) :
    (3*6499+1)^k ≤ 2^l*6499^k := by
  have a := Nat.pow_le_pow_left (Nat.le_of_lt price_gap) k
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at a
  have b := Nat.mul_le_mul_right (6499^(6309*k)) (Nat.pow_le_pow_right
    (by decide : 0 < 2) h)
  have c := Nat.le_trans a b
  rw [Nat.mul_comm 6309 k,Nat.mul_comm 6309 l,Nat.pow_mul, Nat.pow_mul,Nat.pow_mul,
    ←Nat.mul_pow] at c
  exact (Nat.pow_le_pow_iff_left (by decide : 6309 ≠ 0)).mp c

private theorem plus {a b c d : Nat} (l : a = c) (r : b = d) : a+b = c+d := by rw [l,r]

/-- Keep the remaining geometric term, so that taking a further odd step
at the beginning of the history can be paid for without any rounding. -/
private theorem paid {v n : Nat} (h : SuffixBound 6309 10000 v n) :
    (3*6499+1)^odd n v*err n v + 2^n*6499*(3*6499)^odd n v ≤
      2^n*6499*(3*6499+1)^odd n v := by
  induction n generalizing v with
  | zero => simp [odd,err,run]
  | succ n ih =>
    have a := ih (v := T v) (fun i r e => h (i+1) r (by omega))
    have p := score_power (k := odd (n+1) v) (l := n+1) (h 0 _ (by omega))
    rw [odd] at p
    rw [next,odd]
    by_cases e : v%2 = 0
    · simp only [e, Nat.add_zero, Nat.mul_zero, Nat.pow_succ 2 n]
      calc
        _ = 2*((3*6499+1)^odd n (T v)*err n (T v) + 2^n*6499*(3*6499)^odd n (T v)) := by
                rw [Nat.mul_add]; ac_rfl
        _ ≤ 2*(2^n*6499*(3*6499+1)^odd n (T v)) := Nat.mul_le_mul_left _ a
        _ = _ := by ac_rfl
    have e1 : v%2 = 1 := by omega
    rw [e1,Nat.mul_one]
    rw [e1] at p
    have b : (3*6499+1)^(odd n (T v)+1)*3^odd n (T v) ≤
        2^(n+1)*6499*(3*6499)^odd n (T v) := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ p)
      rw [Nat.mul_pow,Nat.pow_succ 6499]
      exact Nat.le_of_eq (by ac_rfl)
    let m := odd n (T v)
    let F := 3*6499+1
    have h1 := Nat.add_le_add_left b (F^(m+1)*(2*err n (T v)))
    rw [Nat.mul_add (F^(m+1))]
    calc
      _ ≤ (F^(m+1)*(2*err n (T v)) + 2^(n+1)*6499*(3*6499)^m) +
          2^(n+1)*6499*(3*6499)^(m+1) := Nat.add_le_add_right h1 _
      _ = (2*F)*(F^m*err n (T v) + 2^n*6499*(3*6499)^m) := by
        rw [Nat.pow_succ F,Nat.pow_succ 2,Nat.pow_succ (3*6499),
          Nat.mul_add (2*F),Nat.add_assoc]
        refine plus ?_ ?_
        · ac_rfl
        calc
          _ = 2^n*2*6499*(3*6499)^m * (3*6499+1) := by
            rw [Nat.mul_add, Nat.mul_one]; ac_rfl
          _ = _ := by change _ * F = _; ac_rfl
      _ ≤ (2*F)*(2^n*6499*F^m) := Nat.mul_le_mul_left _ a
      _ = _ := by change _ = 2^(n+1)*6499*F^(m+1); rw [Nat.pow_succ 2,Nat.pow_succ F]; ac_rfl

theorem suffix_error {v n : Nat} (h : SuffixBound 6309 10000 v n) :
    err n v ≤ 2^n*6499 := by
  have a := paid h
  rw [Nat.mul_comm (2^n*6499) ((3*6499+1)^odd n v)] at a
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) a)
    (Nat.pow_pos (by decide))

def room (v : Nat) := 6500+v.sqrt

/-- Uniform bound for the actual lower end of the site list. -/
theorem small_room {v : Nat} (h : 32768 < v) : 4*room v < v := by
  unfold room
  by_cases c : v.sqrt < 200
  · omega
  have a := Nat.le_trans (Nat.mul_le_mul_right v.sqrt (by omega : 200 ≤ v.sqrt))
    (Nat.sqrt_le v)
  omega

private theorem sqrt_scale {x y a b : Nat} (le : a ≤ b)
    (scale : a*x ≤ b*y) : a*x.sqrt ≤ b*(y.sqrt+1) := by
  have p := Nat.mul_le_mul_left (a*a) (Nat.sqrt_le x)
  have q := Nat.mul_le_mul_left a scale
  have s := Nat.mul_le_mul_right (b*y) le
  have t := Nat.mul_le_mul_left (b*b) (Nat.le_of_lt (Nat.lt_succ_sqrt y))
  apply Nat.le_of_not_lt
  intro h
  have less := Nat.mul_lt_mul_of_lt_of_lt h h
  apply Nat.not_le_of_lt less
  calc
    _ = (a*a)*(x.sqrt*x.sqrt) := by ac_rfl
    _ ≤ a*a*x := p
    _ = a*(a*x) := by ac_rfl
    _ ≤ a*(b*y) := q
    _ ≤ b*(b*y) := s
    _ = b*b*y := by ac_rfl
    _ ≤ b*b*(y.sqrt.succ*y.sqrt.succ) := t
    _ = _ := by ac_rfl

def Fits (v j u n : Nat) : Prop :=
  err j v + 3^odd j v * u ≤ 2^j*n

/-- Starting with an allowance at x, take a suffix-controlled cut. -/
theorem suffix_fits {x l : Nat} (h : SuffixBound 6309 10000 x l) :
    Fits x l x.sqrt (room (run l x)) := by
  have slope : 3^odd l x ≤ 2^l := by
    have a := score_power (k := odd l x) (l := l) (h 0 l (by omega))
    have z := Nat.pow_le_pow_left (by decide : 3*6499 ≤ 3*6499+1) (odd l x)
    rw [Nat.mul_pow] at z
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans z a) (Nat.pow_pos (by decide))
  have p := sqrt_scale slope (odd_lower l x)
  have u := Nat.add_le_add (suffix_error h) p
  rw [← Nat.mul_add, show 6499+((run l x).sqrt+1)=room (run l x) by unfold room; omega] at u
  exact u

theorem first_fits {v j : Nat} (h : Weak v j)
    (cost : 2^j*j + 3^odd j v*room v ≤ 2^j*(run j v).sqrt) :
    Fits v j (room v) (run j v).sqrt :=
  Nat.le_trans (Nat.add_le_add_right (weak_error h) _) cost

theorem Fits.trans {v j l u m n : Nat} (p : Fits v j u m)
    (q : Fits (run j v) l m n) : Fits v (j+l) u n := by
  unfold Fits at *
  rw [compose,odd_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = 2^j*err l (run j v) + 3^odd l (run j v)*(err j v + 3^odd j v*u) := by
      rw [Nat.mul_add]; ac_rfl
    _ ≤ 2^j*err l (run j v) + 3^odd l (run j v)*(2^j*m) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _
    _ = 2^j*(err l (run j v)+3^odd l (run j v)*m) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ 2^j*(2^l*n) := Nat.mul_le_mul_left _ q
    _ = _ := by ac_rfl

theorem fresh_fits {v j l : Nat} (h : Weak v j)
    (cost : 2^j*j + 3^odd j v*room v ≤ 2^j*(run j v).sqrt)
    (cut : SuffixBound 6309 10000 (run j v) l) :
    Fits v (j+l) (room v) (room (run (j+l) v)) := by
  rw [run_add]
  exact (first_fits h cost).trans (suffix_fits cut)

theorem initial_fits {v l : Nat} (h : SuffixBound 6309 10000 v l) :
    Fits v l 0 (room (run l v)) := by
  unfold Fits
  rw [Nat.mul_zero, Nat.add_zero]
  exact Nat.le_trans (suffix_error h) (Nat.mul_le_mul_left _ (by unfold room; omega))

end Collatz.RestartStudy.VisitCost
