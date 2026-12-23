import Relaunch.VisitCost

/-!
The prefix rule at 6309/10000 down to the actual table cutoff.
In particular the entry argument covers openings that land in the table.
-/
namespace Collatz.RestartStudy.VisitSites
open ShortReversal RankFloor MinimumRecord VisitCost

def Strong (y n : Nat) := ∀ i, 0 < i → i ≤ n → 6309*i < 10000*odd i y

def Site (v : Nat) := v ≤ 65536 ∨ Strong v v.log2

theorem half (n y : Nat) : y ≤ 2^n*run n y := by
  have h := Nat.mul_le_mul_right y (show 1 ≤ 3^odd n y from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (odd_lower n y)

theorem octave {y n v : Nat} (hy : 0 < y) (hit : run n y = v) :
    y.log2 ≤ n + v.log2 := by
  have h := half n y
  rw [hit] at h
  have a := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self
    (Nat.pow_pos (by decide)))
  rw [←Nat.pow_add,←Nat.add_assoc] at a
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : y ≠ 0)).mpr a)

private theorem short : ∀ i : Fin 19, 2^i.val ≤ 3^(6309*i.val/10000+1) := by decide

/-- A positive-score prefix cannot fall from above the table into the
table within the tested length of its start. -/
theorem no_short_entry {y n : Nat} (above : 65536 < y)
    (small : run n y ≤ 65536) (lead : Strong y n) : y.log2 < n := by
  apply Nat.lt_of_not_ge
  intro len
  have lenbound := Nat.le_trans (Nat.pow_le_pow_right (by decide) len :
    2^n ≤ 2^y.log2) (Nat.log2_self_le (by omega : y ≠ 0))
  have a := Nat.le_trans (Nat.mul_le_mul_left (3^odd n y) lenbound) (odd_lower n y)
  rw [Nat.mul_comm] at a
  have b := Nat.le_of_mul_le_mul_left a (Nat.pow_pos (by decide))
  have k : odd n y ≤ 10 := by
    apply Nat.le_of_not_lt
    intro h
    have c := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 11 ≤ odd n y by omega)
    change 177147 ≤ _ at c
    omega
  have np : 0 < n := by
    by_cases e : n = 0
    · rw [e,run] at small
      omega
    omega
  have g := lead n np (Nat.le_refl _)
  have e : 2^n ≤ 3^(6309*n/10000+1) := short ⟨n, by omega⟩
  have d := Nat.le_trans e (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 6309*n/10000+1 ≤ odd n y by omega))
  have c := Nat.le_trans (Nat.mul_le_mul_right y d) (odd_lower n y)
  have f := Nat.le_of_mul_le_mul_left c (Nat.pow_pos (by decide))
  omega

theorem back {y v n : Nat} (hit : run n y = v) (ok : Site v) (lead : Strong y n) :
    Site y := by
  by_cases small : y ≤ 65536
  · exact Or.inl small
  right
  intro i ip hi
  by_cases early : i ≤ n
  · exact lead i ip early
  rcases ok with tab | good
  · have a := no_short_entry (y := y) (n := n) (by omega) (by omega) lead
    omega
  have a := octave (by omega : 0 < y) hit
  have t := good (i-n) (by omega) (by omega)
  have u : 6309*n ≤ 10000*odd n y := by
    by_cases np : 0 < n
    · exact Nat.le_of_lt (lead _ np (Nat.le_refl _))
    omega
  have add := odd_add n (i-n) y
  rw [Nat.add_sub_of_le (by omega : n ≤ i),hit] at add
  omega

theorem follows {y n l : Nat} (cut : LastCut 6309 10000 y n l) :
    Strong (run l y) (n-l) := by
  intro i ip h
  have hl := cut.1
  exact cut.following i ip (by omega)

theorem at_end {y v n l : Nat} (hit : run n y = v) (ok : Site v)
    (cut : LastCut 6309 10000 y n l) : Site (run l y) := by
  have h : run (n-l) (run l y) = v := by
    rw [← run_add, Nat.add_sub_of_le cut.1,hit]
  exact back h ok (follows cut)

theorem first_suffix {y v n : Nat} (hit : run n y = v) (ok : Site v)
    (prior : ∀ i, i < n → ¬Site (run i y)) : SuffixBound 6309 10000 y n := by
  obtain ⟨l,c⟩ := last_exists 6309 10000 y n
  have g := at_end hit ok c
  have h := c.1
  have e : l = n := Nat.le_antisymm h (Nat.le_of_not_lt (fun z => prior l z g))
  rw [←e]
  exact c.suffix

theorem entry_error {y v n : Nat} (hit : run n y = v) (ok : Site v)
    (prior : ∀ i, i < n → ¬Site (run i y)) :
    err n y ≤ 2^n*6499 := suffix_error (first_suffix hit ok prior)

end Collatz.RestartStudy.VisitSites
