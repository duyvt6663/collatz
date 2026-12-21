import Relaunch.Window

/-! A finite jump forced by the width of a repeated row word.
A quiet tail at any of the eight centers gives a signed integer
orbit after clearing a denominator of seven. -/
namespace Collatz.RestartStudy
open private tiny_center same_center from Relaunch.DigitLift

def Adjusted (p : Path) (z : ℕ → ℤ) (n : ℕ) :=
  ∀ i<n, if p.kind i then 2*z (i+1)=3*z i-7 else 8*z (i+1)=9*z i

def tailCode (p : Path) (a : ℕ) (i : ℕ) : ℕ → ℤ
  | 0 => -(a : ℤ)
  | n+1 => 7*(p.digit i : ℤ)+(width (p.kind i) : ℤ)*tailCode p a (i+1) n

theorem Path.width_head (p : Path) (i n : ℕ) :
    blockWidth p i (n+1)=width (p.kind i)*blockWidth p (i+1) n := by
  rw [add_comm n 1,p.block_split]
  simp [blockWidth]

theorem Path.code_bound (p : Path) {a : ℕ} (ha : a≤7) (i n : ℕ) :
    -7*(blockWidth p i n : ℤ) ≤ tailCode p a i n ∧
      tailCode p a i n ≤ 7*(blockWidth p i n : ℤ)-7 := by
  induction n generalizing i with
  | zero => rw [blockWidth,tailCode];omega
  | succ n ih =>
    have t := ih (i+1)
    have b : p.digit i < width (p.kind i) := (p.move i).1
    rw [p.width_head,tailCode]
    cases o : p.kind i <;>
      simp only [width,o,Bool.false_eq_true,if_true,if_false,Nat.cast_mul,
        Nat.cast_ofNat] at b ⊢ <;> omega

theorem Path.code_const (p : Path) (a i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → markAt p j=a) : tailCode p a i n=-(a:ℤ) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e := h i le_rfl (by omega)
    rw [tailCode,ih (i+1) (fun j l u => h j (by omega) (by omega))]
    unfold markAt center at e
    cases o : p.kind i <;>
      simp only [width,o,Bool.false_eq_true,if_false,if_true,Nat.cast_ofNat] at e ⊢ <;> omega

theorem Path.quiet_model (p : Path) {k n : ℕ} (hk : 1≤k) (kn : k<n)
    (quiet : ∀ j, k≤j → j<n → Tiny (p.node j) (p.node (j+1)) (p.kind j)) :
    ∃ z, Adjusted p z n ∧ (∃ c : ℤ, z 0=91+27*c) ∧
      (z 0).natAbs+7 ≤ 7*27*blockWidth p 0 k := by
  let a := markAt p k
  have ha : a ≤ 7 := by
    have b : p.digit k < width (p.kind k) := (p.move k).1
    unfold a markAt center
    cases o : p.kind k <;> simp only [width,o,Bool.false_eq_true,if_true,if_false] at b ⊢ <;> omega
  have big (i : ℕ) (l : k ≤ i) : 81≤(p.node i).scale := by
    have b : 3^1 ≤ (3:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have := (p.scale_bound i).1
    omega
  have same (i : ℕ) (l : k ≤ i) (u : i<n) : markAt p i=a := by
    induction i,l using Nat.le_induction with
    | base => rfl
    | succ i l ih =>
      rw [←ih (by omega)]
      exact (same_center (tiny_center (p.move i) (quiet i l (by omega)) (big i l)).2
        (tiny_center (p.move (i+1)) (quiet _ (by omega) u) (big _ (by omega))).1).symm
  let c (i : ℕ) := tailCode p a i (n-i)
  have init : c 0=tailCode p a 0 k := by
    have all (i : ℕ) (l : i ≤ k) : c i=tailCode p a i (k-i) := by
      induction l using Nat.decreasingInduction with
      | self =>
        unfold c
        rw [Nat.sub_self,tailCode]
        exact p.code_const a k (n-k) (fun j h g => same j h (by omega))
      | of_succ i h ih =>
        unfold c at *
        rw [show n-i=n-(i+1)+1 by omega,show k-i=k-(i+1)+1 by omega,tailCode,tailCode,ih]
    simpa using all 0 (by omega)
  let z (i : ℕ) := 7*((p.node i).base:ℤ)+((p.node i).scale:ℤ)*c i
  have start : z 0=91+27*c 0 := by unfold z;rw [p.start];rfl
  refine ⟨z,?_,⟨_,start⟩,?_⟩
  · intro i h
    have b : c i=7*(p.digit i:ℤ)+(width (p.kind i):ℤ)*c (i+1) := by
      unfold c
      rw [show n-i=n-(i+1)+1 by omega,tailCode]
    have e := p.move i
    unfold Edge val at e
    unfold z
    rw [b]
    cases o : p.kind i <;>
      simp only [o,width,if_true,Bool.false_eq_true,if_false,Nat.cast_ofNat] at e ⊢
    · obtain ⟨_,sc,t⟩ := e
      zify at sc t
      rw [sc]
      linear_combination 7*t
    · obtain ⟨_,sc,t⟩ := e
      zify at sc t
      rw [sc]
      linear_combination 7*t
  · rw [start,init]
    have := p.code_bound ha 0 k
    omega

variable {p : Path} {z : ℕ → ℤ} {n : ℕ}

theorem Adjusted.strict (s : Adjusted p z n) (rootEq : ∃ c : ℤ, z 0=91+27*c)
    {a b : ℕ} (lt : a<b) (last : b≤n) :
    0<(z b-z a).natAbs ∧ (z b-z a).natAbs ≤ (z b).natAbs := by
  obtain ⟨c,eq⟩ := rootEq
  have inc (i : ℕ) (l : i<n) :
      (z i<0 → z (i+1)<z i) ∧ (7<z i → z i<z (i+1)) := by
    have t := s i l
    split at t <;> omega
  have sign (i : ℕ) (l : i≤n) : z i<0 ∨ 7<z i := by
    induction i with
    | zero => omega
    | succ i ih => have := ih (by omega);have := inc i (by omega);omega
  have between (j : ℕ) (l : a<j) (h : j≤n) :
      (z j < z a ∧ z a<0) ∨ (7<z a ∧ z a < z j) := by
    induction j,l using Nat.le_induction with
    | base => rw [Nat.succ_eq_add_one];have := sign a (by omega);have := inc a (by omega);omega
    | succ j l ih => have := ih (by omega);have := inc j (by omega);omega
  have := between b lt last
  omega

theorem Adjusted.height (s : Adjusted p z n) {k : ℕ}
    (cap : (z 0).natAbs+7 ≤ 7*27*blockWidth p 0 k) (i : ℕ) (l : i≤n) :
    blockWidth p 0 i*((z i).natAbs+7) ≤ 7*(p.node i).scale*blockWidth p 0 k := by
  induction i with
  | zero => rw [p.start,blockWidth,one_mul];exact cap
  | succ i ih =>
    have b := ih (by omega)
    have t := s i (by omega)
    have e := p.move i
    have sc : (p.node (i+1)).scale=factor (p.kind i)*(p.node i).scale := by
      unfold Edge at e
      unfold factor
      split at e <;> split <;> first | contradiction | exact e.2.1
    have step : width (p.kind i)*((z (i+1)).natAbs+7) ≤
        factor (p.kind i)*((z i).natAbs+7) := by
      cases o : p.kind i <;> simp only [width,factor,o,if_true,Bool.false_eq_true,if_false] at t ⊢ <;>
        omega
    rw [blockWidth,zero_add,sc,mul_assoc]
    apply (Nat.mul_le_mul_left _ step).trans
    rw [Nat.mul_left_comm (blockWidth _ _ _)]
    exact (Nat.mul_le_mul_left _ b).trans (le_of_eq (by ring))

def Matches (p : Path) (a b L : ℕ) := ∀ i<L, p.kind (a+i)=p.kind (b+i)

theorem Adjusted.matches (s : Adjusted p z n) {a b L : ℕ}
    (u : a+L≤n) (v : b+L≤n) (word : Matches p a b L) :
    blockWidth p b L ∣ (z b-z a).natAbs := by
  induction L generalizing a b with
  | zero => exact one_dvd _
  | succ L ih =>
    have sa := s a (by omega)
    have sb := s b (by omega)
    have eq : p.kind a=p.kind b := word 0 (by omega)
    rw [eq] at sa
    have h := ih (a:=a+1) (b:=b+1) (by omega) (by omega)
      (fun i l => by rw [add_assoc,add_assoc b,add_comm 1 i];apply word;omega)
    rw [p.width_head]
    cases o : p.kind b <;>
      simp only [o,width,if_true,Bool.false_eq_true,if_false] at sa sb ⊢
    · have t : 8*(z (b+1)-z (a+1)).natAbs=9*(z b-z a).natAbs := by omega
      have cp : Nat.Coprime (8*blockWidth p (b+1) L) 9 := by
        have odd (j : ℕ) : Nat.Coprime (blockWidth p (b+1) j) 9 := by
          induction j with
          | zero => exact Nat.coprime_one_left _
          | succ j k =>
            rw [blockWidth]
            exact k.mul_left (by unfold width;split <;> decide)
        exact (show Nat.Coprime 8 9 by decide).mul_left (odd _)
      apply cp.dvd_of_dvd_mul_left
      rw [←t];exact Nat.mul_dvd_mul_left 8 h
    · have t : 2*(z (b+1)-z (a+1)).natAbs=3*(z b-z a).natAbs := by omega
      have cp : Nat.Coprime (2*blockWidth p (b+1) L) 3 := by
        have odd (j : ℕ) : Nat.Coprime (blockWidth p (b+1) j) 3 := by
          induction j with
          | zero => exact Nat.coprime_one_left _
          | succ j k =>
            rw [blockWidth]
            exact k.mul_left (by unfold width;split <;> decide)
        exact (show Nat.Coprime 2 3 by decide).mul_left (odd _)
      apply cp.dvd_of_dvd_mul_left
      rw [←t];exact Nat.mul_dvd_mul_left 2 h

/-- Test at arbitrary cutoff k, using two matching words at a and b.
    No assumption of integrality or eventual behavior. -/
theorem Path.repeat_forces (p : Path) {a b L k : ℕ}
    (lt : a<b) (word : Matches p a b L)
    (hk : 1≤k) (kn : k<b+L)
    (wide : 7*(p.node b).scale ≤ blockWidth p k (b+L-k)) :
    ∃ j, k≤j ∧ j<b+L ∧ ¬Tiny (p.node j) (p.node (j+1)) (p.kind j) := by
  by_contra! quiet
  obtain ⟨z,s,r,cap⟩ := p.quiet_model hk kn quiet
  have u := s.strict r lt (by omega)
  have d := s.matches (by omega : a+L≤b+L) le_rfl word
  have h := s.height cap b (by omega)
  have t : blockWidth p b L < (z b).natAbs+7 :=
    (Nat.le_of_dvd u.1 d).trans_lt (by omega)
  have nz : 0 < blockWidth p 0 b :=
    lt_of_lt_of_le (by positivity) (p.block_lower 0 b)
  have small := (Nat.mul_lt_mul_of_pos_left t nz).trans_le h
  have eq : blockWidth p 0 b * blockWidth p b L =
      blockWidth p 0 k * blockWidth p k (b+L-k) := by
    have h1 := p.block_split 0 b L
    have h2 := p.block_split 0 k (b+L-k)
    rw [Nat.add_sub_of_le kn.le] at h2
    simpa only [zero_add] using h1.symm.trans h2
  rw [eq,mul_comm (7*_)] at small
  exact small.not_ge (Nat.mul_le_mul_left _ wide)

/-- If the cutoff is already beyond the two candidate edges, the forced
    jump at a restart contradicts even a single ordinary survivor. -/
theorem Link.repeat_excludes {q : Path} {d m u : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (hu : u%18=9)
    {i b L k : ℕ} (lt : i<b) (word : Matches q i b L)
    (hk : 1≤k) (kn : k<b+L)
    (wide : 7*(q.node b).scale ≤ blockWidth q k (b+L-k))
    (late : 21*(m*nextU u)<cost p (d+k)) :
    ¬Survives u := by
  intro s
  obtain ⟨j,l,_,hit⟩ := q.repeat_forces lt word hk kn wide
  have z := late.trans_le (p.cost_mono (show d+k≤d+j by omega))
  exact hit ((h.test a s hu j (by omega)).2 z)

/-- Force a jump on the original reading, after any requested physical
    date whose transfer budget has been reached at the cutoff. -/
theorem Link.repeat_transfer {q : Path} {d m : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) {i b L k N : ℕ} (lt : i<b) (word : Matches q i b L)
    (hk : 1≤k) (kn : k<b+L)
    (wide : 7*(q.node b).scale ≤ blockWidth q k (b+L-k))
    (big : 113≤(p.node N).scale)
    (late : 2*blockWidth p 0 N*m≤blockWidth p 0 (d+k)) :
    ∃ t, N≤t ∧ t<d+(b+L) ∧ ¬Tiny (p.node t) (p.node (t+1)) (p.kind t) := by
  obtain ⟨j,l,u,hit⟩ := q.repeat_forces lt word hk kn wide
  have mono := p.cost_mono (show d+k≤d+j by omega)
  unfold cost at mono
  obtain ⟨t,y,z,g⟩ := h.after big (late.trans (by omega)) hit
  exact ⟨t,y,by omega,g⟩

/-- No single branch with repetitions of unbounded relative width
    can be eventually quiet. -/
def WideRepeats (p : Path) : Prop :=
  ∀ R : ℕ, ∃ a b L, a<b ∧ Matches p a b L ∧
    R*(p.node b).scale ≤ blockWidth p 0 (b+L)

theorem WideRepeats.recurrent (h : WideRepeats p) (N : ℕ) :
    ∃ j≥N, ¬Tiny (p.node j) (p.node (j+1)) (p.kind j) := by
  let k := N+1
  obtain ⟨a,b,L,lt,word,big⟩ := h (blockWidth p 0 k*7)
  rw [mul_assoc] at big
  have pos : 0 < blockWidth p 0 k := lt_of_lt_of_le (by positivity) (p.block_lower 0 k)
  have kn : k < b+L := by
    by_contra! e
    have z := p.cost_mono e
    unfold cost at z
    have := Nat.mul_le_mul_left (blockWidth p 0 k)
      (show 2 ≤ 7*(p.node b).scale by have := (p.scale b).1;omega)
    omega
  have eq := p.block_split 0 k (b+L-k)
  rw [Nat.add_sub_of_le kn.le,zero_add] at eq
  rw [eq] at big
  obtain ⟨j,l,_,hit⟩ := p.repeat_forces lt word (by unfold k;omega : 1≤k) kn
    (Nat.le_of_mul_le_mul_left big pos)
  exact ⟨j,by unfold k at l;omega,hit⟩

/-- A row-only bound. If a repeated word starts again at b and
    finishes at b+L, its length controls how late the jump must be. -/
theorem Path.match_deadline (p : Path) {a b L k : ℕ}
    (lt : a<b) (word : Matches p a b L) (hk : 1≤k)
    (long : 7*cost p k*3^b ≤ 2^(b+L)) :
    ∃ j, k≤j ∧ j<b+L ∧ ¬Tiny (p.node j) (p.node (j+1)) (p.kind j) := by
  have sc := p.scale_cost 0 b
  rw [zero_add,p.start] at sc
  change 2^b*(p.node b).scale ≤ 3^b*blockWidth p 0 b*27 at sc
  have big : blockWidth p 0 k*(7*(p.node b).scale) ≤ blockWidth p 0 (b+L) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^b)
    calc
      _ = 7*blockWidth p 0 k*(2^b*(p.node b).scale) := by ring
      _ ≤ 7*blockWidth p 0 k*(3^b*blockWidth p 0 b*27) :=
        Nat.mul_le_mul_left _ sc
      _ = blockWidth p 0 b*(7*cost p k*3^b) := by unfold cost;ring
      _ ≤ blockWidth p 0 b*2^(b+L) := Nat.mul_le_mul_left _ long
      _ = 2^b*(blockWidth p 0 b*2^L) := by rw [pow_add];ring
      _ ≤ _ := by
        rw [p.block_split 0 b L,zero_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.block_lower b L))
  have pos : 0 < blockWidth p 0 k := lt_of_lt_of_le (by positivity) (p.block_lower 0 k)
  have kn : k < b+L := by
    by_contra! e
    have z := p.cost_mono e
    unfold cost at z
    have := Nat.mul_le_mul_left (blockWidth p 0 k)
      (show 2 ≤ 7*(p.node b).scale by have := (p.scale b).1;omega)
    omega
  have eq := p.block_split 0 k (b+L-k)
  rw [Nat.add_sub_of_le kn.le,zero_add] at eq
  rw [eq] at big
  exact p.repeat_forces lt word hk kn (Nat.le_of_mul_le_mul_left big pos)

/-- One match forces a jump beyond both candidate dates, even on a
    symbolic branch. X need not come from an actual surviving orbit. -/
theorem Path.past_pair (p : Path) {a b L t X : ℕ}
    (lt : a<b) (word : Matches p a b L) (low : cost p t ≤ 12*X)
    (long : 5376*X*3^b ≤ 2^(b+L)) :
    ∃ j, t+2≤j ∧ j<b+L ∧ ¬Tiny (p.node j) (p.node (j+1)) (p.kind j) := by
  apply p.match_deadline lt word (by omega)
  have := (p.cost_step t).2
  have hstep := (p.cost_step (t+1)).2
  rw [Nat.add_assoc] at hstep
  change cost p (t+2) ≤ _ at hstep
  exact (Nat.mul_le_mul_right _ (by omega : 7*cost p (t+2) ≤ 5376*X)).trans long

theorem Reads.no_long_match {u a b L : ℕ} (read : Reads p u)
    (s : Survives u) (hu : u%18=9) (lt : a<b) (word : Matches p a b L) :
    2^(b+L)<5376*nextU u*3^b := by
  obtain ⟨m,c,h⟩ := (Restart.refl p).link
  have sc := h.scale 0
  rw [add_zero,p.start] at sc
  change 27=m*27 at sc
  have eq : m=1 := by omega
  obtain ⟨t,low,_,_,last⟩ := h.two_dates read s hu
  rw [zero_add,eq] at low
  by_contra! long
  obtain ⟨j,l,_,hit⟩ := p.past_pair lt word (t:=t) (by omega) long
  rcases last with v|v <;> exact hit (v.2 j (by omega))

end Collatz.RestartStudy
