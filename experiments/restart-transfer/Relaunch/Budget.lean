import Relaunch.Center

/-! A one-depth obstruction with explicit control of the height budget. -/
namespace Collatz.RestartStudy.Packet
open Finset

variable {k n m B : ℕ}

def laterRows (k i : ℕ) := rows k (i+1)

theorem drop_first (k n : ℕ) :
    Mul (rows k) (n+1) = 9*Mul (laterRows k) n ∧
    Den (rows k) (n+1) = 8*Den (laterRows k) n := by
  induction n with
  | zero => simp [Mul,Den,factor,width,rows]
  | succ i ih =>
    rw [Mul,Den,ih.1,ih.2,Mul,Den,Nat.mul_assoc,Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem live.truncate (h : live k n) (le : m≤n) : live k m :=
  fun i l => h i (l.trans_le le)

theorem live.budget (h : live k n) (p : 0<k) :
    (2*total k n+5*k)*Den (rows k) (n+1) ≤ 48*k*Mul (rows k) (n+1) := by
  have path (i : ℕ) (l : i<n) :
      Allowed (state k i) ∧ laterRows k i=decide (state k i %2=1) ∧
      nextU (state k i)=state k (i+1) :=
    ⟨h i l,rfl,(Function.iterate_succ_apply' _ _ _).symm⟩
  have e : state k 0=3*k := rfl
  obtain ⟨_,_,hi,s⟩ := growth_full (by rw [e];omega : 2≤state k 0) path
  rw [e] at hi s
  change total k n + 8*(3*k) ≤ 9*state k n at s
  rw [(drop_first k n).1,(drop_first k n).2]
  calc
    _ ≤ 18*state k n*(8*Den (laterRows k) n) := Nat.mul_le_mul_right _ (by omega)
    _ = 144*(Den (laterRows k) n * state k n) := by ring
    _ ≤ 144*(Mul (laterRows k) n * (3*k)) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

theorem live.passes (h : live k n) (p : 0<k) (b : 48*k≤B) : Passes B n := by
  have cap := (h.budget p).trans (Nat.mul_le_mul_right _ b)
  have room : 2*total k n+5*k ≤ ceilingScore B k n :=
    (Nat.le_div_iff_mul_le (Den_pos _ _)).mpr cap
  exact (passes_iff_seeds B n).mpr ⟨k,p,by omega,h,(center_suffices room).enough p h⟩

/-- Failure once at this enlarged budget excludes every later test at B. -/
theorem pass_earlier (h : Passes B n) (le : m≤n) : Passes (18*(B+1)) m := by
  obtain ⟨k,p,b,ok,_⟩ := (passes_iff_seeds B n).mp h
  exact (ok.truncate le).passes p (by omega)

theorem one_depth :
    (∀ B, ∃ N, ∀ n≥N, ¬Passes B n) ↔ ∀ B, ∃ n, ¬Passes B n := by
  constructor
  · intro h b
    obtain ⟨n,hn⟩ := h b
    exact ⟨n,hn n le_rfl⟩
  · intro h b
    obtain ⟨m,fail⟩ := h (18*(b+1))
    exact ⟨m,fun _ le ok => fail (pass_earlier ok le)⟩

/-- The family with only one weighted sum and an explicit scalar bound
    has exactly the same universal failure question. -/
theorem scalar_criterion :
    (∀ B, ∃ N, ∀ n≥N, ¬Passes B n) ↔
    ∀ B, ∃ n, ∀ k, 0<k → live k n →
      B*Mul (rows k) (n+1) < (2*total k n+5*k)*Den (rows k) (n+1) := by
  constructor
  · intro h b
    obtain ⟨n,fail⟩ := one_depth.mp h b
    refine ⟨n,fun k p ok => ?_⟩
    by_contra! cap
    have room : 2*total k n+5*k ≤ ceilingScore b k n :=
      (Nat.le_div_iff_mul_le (Den_pos _ _)).mpr cap
    let H := ceilingScore b k n
    have count := (center_suffices room).enough p ok
    exact fail ⟨rows k,_,H,_,rfl,room_scale _ _,Nat.div_mul_le_self _ _,
      (seed_model ok).consistent H,count.trans (card_le_card (exact_subset _ _ _))⟩
  · intro h b
    obtain ⟨m,low⟩ := h (18*(b+1))
    refine ⟨m,fun n le ok => ?_⟩
    obtain ⟨k,p,cap,g,_⟩ := (passes_iff_seeds b n).mp ok
    have f := g.truncate le
    exact (low k p f).not_ge ((f.budget p).trans (Nat.mul_le_mul_right _ (by omega)))

/-- A transfer theorem for a finite exhaustive computation. -/
theorem coverage_excludes {K N : ℕ} (coverage : ∀ k, 0<k → k≤K → ¬live k N)
    (bound : 3*(B+1)<8*(K+1)) (late : N≤n) : ¬Passes B n := by
  intro h
  obtain ⟨k,p,b,ok,_⟩ := (passes_iff_seeds B n).mp h
  exact coverage k p (by omega) (ok.truncate late)

end Collatz.RestartStudy.Packet
