import Relaunch.Basic

/-! Kernel checks for individual finite stops. Coverage of the whole interval
    is a separate computation. δ=1 is F and δ=5 is the scaled auxiliary map. -/
namespace Collatz.RestartStudy.Packet

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def recordMap (δ x : ℕ) : ℕ := if x%2=1 then (3*x-δ)/2 else 9*x/8

theorem recordMap_one : recordMap 1=nextU := rfl

def bitTotal (δ y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bitTotal δ y n + if (recordMap δ)^[n] y%2=1 then 1 else 3

def RecordAt (δ y n cost : ℕ) : Prop :=
  (∀ i<n, Allowed ((recordMap δ)^[i] y)) ∧ ¬Allowed ((recordMap δ)^[n] y) ∧
    bitTotal δ y n=cost

private def scan (δ y : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (y,0,true)
  | n+1 =>
    let (x,c,ok) := scan δ y n
    if x%2=1 then (recordMap δ x,c+1,ok)
    else (recordMap δ x,c+3,ok && x%8==0)

private theorem scan_spec (δ y n : ℕ) :
    (scan δ y n).1=(recordMap δ)^[n] y ∧
    (scan δ y n).2.1=bitTotal δ y n ∧
    ((scan δ y n).2.2=true ↔ ∀ i<n, Allowed ((recordMap δ)^[i] y)) := by
  induction n with
  | zero => simp [scan,bitTotal]
  | succ n ih =>
    have e : (∀ i<n+1, Allowed ((recordMap δ)^[i] y)) ↔
        (scan δ y n).2.2=true ∧ Allowed ((recordMap δ)^[n] y) := by
      rw [ih.2.2]
      exact ⟨fun h => ⟨fun i l => h _ (by omega),h n (by omega)⟩,
        fun ⟨h,a⟩ i l => if t : i=n then t.symm ▸ a else h i (by omega)⟩
    rw [e,scan,Function.iterate_succ_apply']
    by_cases g : (recordMap δ)^[n] y%2=1 <;>
      simp [ih.1,ih.2.1,bitTotal,Allowed,g]

private theorem certify {δ y n c z : ℕ} (h : scan δ y n=(z,c,true))
    (q : ¬Allowed z) : RecordAt δ y n c := by
  have e := scan_spec δ y n
  rw [h] at e
  exact ⟨e.2.2.mp rfl,e.1 ▸ q,e.2.1.symm⟩


theorem thirds_length : RecordAt 1 203364080531851927314033 111 155 := by
  apply certify (z:=12757095223907897704768256966570166118410)
  · decide +kernel
  · unfold Allowed; decide

theorem thirds_cost : RecordAt 1 117902582456921265293499 92 164 := by
  apply certify (z:=59446273179422788764287849968636606)
  · decide +kernel
  · unfold Allowed; decide

theorem ordinary_length : RecordAt 1 354172073333963693019 102 140 := by
  apply certify (z:=1369893301176573530024482628866640242)
  · decide +kernel
  · unfold Allowed; decide

theorem ordinary_cost : RecordAt 1 733554162220819262889 90 154 := by
  apply certify (z:=519524375750182062154291990440546)
  · decide +kernel
  · unfold Allowed; decide

theorem scaled_length : RecordAt 5 9733129112159251611597 101 147 := by
  apply certify (z:=7941064199023205571951836232746866794)
  · decide +kernel
  · unfold Allowed; decide

theorem scaled_cost : RecordAt 5 223297712462017311336 98 160 := by
  apply certify (z:=5404142927657696999182890954886548)
  · decide +kernel
  · unfold Allowed; decide

end Collatz.RestartStudy.Packet
