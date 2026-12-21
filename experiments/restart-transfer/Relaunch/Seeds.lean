import Relaunch.Normalize

/-! Reduce the test to a finite list of deterministic integer starts.
    Index n counts the rows after the initial B. -/
namespace Collatz.RestartStudy.Packet
open Finset
open private model_growth from Relaunch.Recover

def state (k i : ℕ) := nextU^[i] (3*k)

def states (k : ℕ) : ℕ → ℤ
  | 0 => 8*(k:ℤ)
  | i+1 => 3*(state k i:ℤ)

def rows (k : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => decide (state k i % 2=1)

def live (k n : ℕ) := ∀ i<n, Allowed (state k i)

def ceilingScore (B k n : ℕ) := B*Mul (rows k) (n+1) / Den (rows k) (n+1)

def succeeds (B k n : ℕ) :=
  live k n ∧ 5^(n+1) ≤ (exactHits (ceilingScore B k n) (states k) (n+1)).card

variable {k n B H : ℕ} {w : ℕ → Bool} {z : ℕ → ℤ}

theorem seed_model (h : live k n) : Model (rows k) (states k) (n+1) := by
  intro i l
  cases i with
  | zero => simp [rows,states,state];ring
  | succ i =>
    have ok := h i (by omega)
    have st : state k (i+1) = nextU (state k i) := Function.iterate_succ_apply' _ _ _
    rw [rows,states,states,st,nextU]
    unfold Allowed at ok
    by_cases o : state k i % 2=1 <;>
      simp only [o,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] <;> omega

theorem Model.seed (m : Model w z (n+1)) (first : w 0=false)
    (fit : ∀ i≤n+1, 0<z i ∧ z i≤3*(H:ℤ))
    (cap : H*Den w (n+1) ≤ B*Mul w (n+1)) :
    ∃ k, 0<k ∧ 8*k≤3*(B+1) ∧ live k n ∧
      (∀ i≤n+1, z i=states k i) ∧ (∀ i<n+1, w i=rows k i) := by
  have start := m 0 (by omega)
  simp only [first,Bool.false_eq_true,if_false,zero_add] at start
  have low := (fit 0 (by omega)).1
  have high : (z 0).toNat-3 ≤ 3*B := by
    have h₁ := model_growth m (n+1) le_rfl
    have h₂ := fit (n+1) le_rfl
    apply Nat.le_of_mul_le_mul_left _ (Mul_pos w (n+1))
    calc
      _ ≤ Den w (n+1) * (3*H) := h₁.trans (Nat.mul_le_mul_left _ (by omega))
      _ = 3*(H*Den w (n+1)) := by ring
      _ ≤ 3*(B*Mul w (n+1)) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
  let k := (z 0).toNat/8
  have eq₀ : z 0=8*(k:ℤ) := by unfold k; omega
  have one (i : ℕ) (l : i<n) (e : z (i+1)=3*(state k i:ℤ)) :
      Allowed (state k i) ∧ w (i+1)=rows k (i+1) ∧
      z (i+1+1)=3*(state k (i+1):ℤ) := by
    have step := m (i+1) (by omega)
    have st : state k (i+1)=nextU (state k i) := Function.iterate_succ_apply' _ _ _
    rw [e] at step
    rw [rows,st,nextU]
    have g := (fit (i+1+1) (by omega)).1
    cases o : w (i+1) <;> simp only [o,Bool.false_eq_true,if_false,if_true] at step
    · have r : state k i%2≠1 := by omega
      exact ⟨Or.inr (by omega),(decide_eq_false r).symm, by rw [if_neg r];omega⟩
    · have r : state k i%2=1 := by omega
      exact ⟨Or.inl r,(decide_eq_true r).symm, by rw [if_pos r];omega⟩
  have eq (i : ℕ) (l : i≤n) : z (i+1)=3*(state k i:ℤ) := by
    induction i with
    | zero => simp [state];omega
    | succ i ih => exact (one i l (ih (by omega))).2.2
  refine ⟨k,by omega,by omega,fun i l => (one i l (eq i l.le)).1,?_,?_⟩
  · rintro (_|i) l
    · exact eq₀
    · exact eq i (by omega)
  · rintro (_|i) l
    · exact first
    · exact (one i (by omega) (eq i (by omega))).2.1

theorem products_congr {v : ℕ → Bool} (h : ∀ i<n, w i=v i) :
    Mul w n=Mul v n ∧ Den w n=Den v n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p := ih (fun i l => h i (by omega))
    simp only [Mul,Den,p.1,p.2,h n (by omega),and_self]

theorem hits_mono {z' : ℕ → ℤ} {H' : ℕ} (h : H≤H') (e : ∀ i≤n, z i=z' i) :
    exactHits H z n ⊆ exactHits H' z' n := by
  intro c m
  have f := (mem_filter.mp m).2
  have a : score z c = score z' c :=
    sum_congr rfl fun i _ => by rw [e i.val (by omega)]
  apply mem_filter.mpr
  rw [←a]
  exact ⟨mem_univ _,f.1,by omega,f.2.2⟩

theorem passes_iff_seeds (B n : ℕ) :
    Passes B n ↔ ∃ k, 0<k ∧ 8*k≤3*(B+1) ∧ succeeds B k n := by
  constructor
  · rintro ⟨w,T,H,r,first,room,cap,a,d⟩
    obtain ⟨z,m,fit,_,count⟩ := d.toExact a room first
    obtain ⟨k,pos,bnd,ok,e,o⟩ := m.seed first fit cap
    obtain ⟨u,v⟩ := products_congr o
    rw [u,v] at cap
    have h : H≤ceilingScore B k n := (Nat.le_div_iff_mul_le (Den_pos _ _)).mpr cap
    exact ⟨k,pos,bnd,ok,count.trans (card_le_card (hits_mono h e))⟩
  · rintro ⟨k,_,_,ok,d⟩
    let H := ceilingScore B k n
    refine ⟨rows k,_,H,_,rfl,room_scale _ _,?_,(seed_model ok).consistent H,?_⟩
    · exact Nat.div_mul_le_self _ _
    · exact d.trans (card_le_card (exact_subset _ _ _))

end Collatz.RestartStudy.Packet
