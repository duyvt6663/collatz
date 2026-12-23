import Collatz.RiseCapsShort
import Collatz.MCycles.Certificate

/-!
# Unconditional (`m ≤ 42`) and Conditional (`m ≤ 111`, Claim C07) Multi-Minimum Cycle Exclusions

Establishes the exact equivalence between `Collatz.RiseCaps.RiseCap.Valid r N B` and
`(Collatz.MCycles.RiseCap.mk r N B).Valid`, discharges all 17 entries of `shortCaps`
and all 30 entries of `riseCaps30` purely inside Lean's kernel (`decide +kernel`), and derives:
- `Collatz.MCycles.noMCyclesUpTo_111_of_verified`: Claim C07 (`m ≤ 111`) from
  `VerifiedBelow (2 ^ 71)` alone with zero cap hypotheses.
- `Collatz.MCycles.noMCyclesUpTo_39`: unconditional `m ≤ 39` from `shortCaps` + `VerifiedBelow (2 ^ 26)`.
- `Collatz.MCycles.noMCyclesUpTo_42`: unconditional `m ≤ 42` from `riseCaps30 ++ shortCaps` +
  `VerifiedBelow (2 ^ 26)` with zero hypotheses.
-/

namespace Collatz.MCyclesUnconditional

open Collatz Collatz.MCycles

/-! ## Part 1: Exact Equivalence `RiseCaps.RiseCap.Valid ↔ MCycles.RiseCap.Valid` -/

lemma padicValNat_two_mul_odd_eq {k q : ℕ} (hq : q % 2 = 1) :
    padicValNat 2 (2 ^ k * q) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : 2 ^ k * q ≠ 0 := by
    have hq0 : q ≠ 0 := by omega
    positivity
  apply le_antisymm
  · by_contra hlt
    have hk1 : k + 1 ≤ padicValNat 2 (2 ^ k * q) := by omega
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ k * q := (padicValNat_dvd_iff_le hne).mpr hk1
    rw [Nat.pow_succ] at hdvd
    rcases hdvd with ⟨m, hm⟩
    have heq : 2 ^ k * q = 2 ^ k * (2 * m) := by linarith
    have hqm := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) heq
    omega
  · exact (padicValNat_dvd_iff_le hne).mp ⟨q, rfl⟩

theorem ctz_eq_padicValNat {x : ℕ} (hx : 0 < x) :
    Collatz.RiseCaps.ctz x = padicValNat 2 x := by
  have hmul : 2 ^ Collatz.RiseCaps.ctz x * (x / 2 ^ Collatz.RiseCaps.ctz x) = x :=
    Nat.mul_div_cancel' (Collatz.RiseCaps.two_pow_ctz_dvd x)
  have hodd : (x / 2 ^ Collatz.RiseCaps.ctz x) % 2 = 1 :=
    Collatz.RiseCaps.div_two_pow_ctz_odd hx
  conv_rhs => rw [← hmul]
  exact (padicValNat_two_mul_odd_eq hodd).symm

theorem riseLen_eq_riseStep_fst (n : ℕ) :
    Collatz.MCycles.riseLen n = (Collatz.RiseCaps.riseStep n).1 := by
  unfold Collatz.MCycles.riseLen Collatz.RiseCaps.riseStep
  exact (ctz_eq_padicValNat (Nat.succ_pos n)).symm

theorem nextValley_eq_riseStep_snd {n : ℕ} (hn : n % 2 = 1) :
    Collatz.MCycles.nextValley n = (Collatz.RiseCaps.riseStep n).2 := by
  unfold Collatz.MCycles.nextValley Collatz.RiseCaps.riseStep
  dsimp only
  rw [riseLen_eq_riseStep_fst]
  dsimp only [Collatz.RiseCaps.riseStep]
  set k := Collatz.RiseCaps.ctz (n + 1)
  set q := (n + 1) / 2 ^ k
  have hk_pos : 0 < k := (Collatz.RiseCaps.riseStep_spec hn).1
  have hq_odd : q % 2 = 1 := Collatz.RiseCaps.div_two_pow_ctz_odd (Nat.succ_pos n)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq_odd
  have h3_ge : 3 ≤ 3 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk_pos
  have h3q : 3 ≤ 3 ^ k * q := by nlinarith
  have hpeak_pos : 0 < 3 ^ k * q - 1 := by omega
  rw [ctz_eq_padicValNat hpeak_pos]

theorem oddStepsInBlocks_eq_riseSum :
    ∀ (r : ℕ) {n : ℕ}, n % 2 = 1 →
      Collatz.MCycles.oddStepsInBlocks r n = Collatz.RiseCaps.riseSum r n
  | 0, _, _ => rfl
  | r + 1, n, hn => by
    simp only [Collatz.MCycles.oddStepsInBlocks, Collatz.RiseCaps.riseSum]
    rw [riseLen_eq_riseStep_fst, nextValley_eq_riseStep_snd hn]
    have hn'_odd : (Collatz.RiseCaps.riseStep n).2 % 2 = 1 :=
      (Collatz.RiseCaps.riseStep_spec hn).2.2.1
    rw [oddStepsInBlocks_eq_riseSum r hn'_odd]

theorem mcycles_riseCap_valid_iff (r N B : ℕ) :
    (Collatz.MCycles.RiseCap.mk r N B).Valid ↔ Collatz.RiseCaps.RiseCap.Valid r N B := by
  constructor
  · intro h n hn hlt
    rw [← oddStepsInBlocks_eq_riseSum r hn]
    exact h n hn hlt
  · intro h n hn hlt
    rw [oddStepsInBlocks_eq_riseSum r hn]
    exact h n hn hlt

theorem mcycles_riseCap_mono {r N₁ N₂ B₁ B₂ : ℕ}
    (h : (Collatz.MCycles.RiseCap.mk r N₂ B₁).Valid) (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂) :
    (Collatz.MCycles.RiseCap.mk r N₁ B₂).Valid := by
  rw [mcycles_riseCap_valid_iff] at h ⊢
  exact Collatz.RiseCaps.riseCap_mono_N_B h hN hB

/-! ## Part 2: Kernel-Certified `shortCaps` (17 entries) and `riseCaps30` (30 entries) -/

/-- Every entry in `Collatz.MCycles.shortCaps` (`short.txt`, 17 entries) is kernel-certified valid. -/
theorem shortCaps_valid : ∀ c ∈ Collatz.MCycles.shortCaps, c.Valid := by
  intro c hc
  simp only [Collatz.MCycles.shortCaps, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_123_128
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_835_842
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_1344_1352
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_2164_2174
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_3485_3494
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_5613_5626
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_9040_9054
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_14558_14573
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_2_23446_23458
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_2_37763_37775
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_2_60821_60836
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_2_97951_97965
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_2_151960_151978
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_79_88
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_3_203_216
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_3_325_340
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCapsShort.riseCap_3_522_539

/-- The 30 kernel-proved 2-rise and 3-rise certificates from `Collatz.RiseCaps`. -/
def riseCaps30 : List Collatz.MCycles.RiseCap :=
  [ ⟨2, 54, 58⟩,
    ⟨2, 123, 128⟩,
    ⟨2, 315, 322⟩,
    ⟨2, 504, 514⟩,
    ⟨2, 807, 819⟩,
    ⟨2, 835, 842⟩,
    ⟨2, 1111, 1120⟩,
    ⟨2, 1344, 1352⟩,
    ⟨2, 1900, 1915⟩,
    ⟨2, 2164, 2174⟩,
    ⟨2, 3485, 3494⟩,
    ⟨2, 4273, 4292⟩,
    ⟨2, 5613, 5626⟩,
    ⟨2, 6978, 6997⟩,
    ⟨2, 9040, 9054⟩,
    ⟨2, 11665, 11686⟩,
    ⟨2, 14558, 14573⟩,
    ⟨2, 17985, 18007⟩,
    ⟨2, 24305, 24328⟩,
    ⟨2, 54, 59⟩,
    ⟨2, 83, 131⟩,
    ⟨2, 315, 323⟩,
    ⟨2, 1107, 1120⟩,
    ⟨3, 36, 47⟩,
    ⟨3, 49, 60⟩,
    ⟨3, 47, 60⟩,
    ⟨3, 79, 88⟩,
    ⟨3, 86, 95⟩,
    ⟨3, 82, 95⟩,
    ⟨3, 122, 135⟩ ]

theorem riseCaps30_valid : ∀ c ∈ riseCaps30, c.Valid := by
  intro c hc
  simp only [riseCaps30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_54_58
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_123_128
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_315_322
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_504_514
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_807_819
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_835_842
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_1111_1120
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_1344_1352
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_1900_1915
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_2164_2174
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_3485_3494
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_4273_4292
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_5613_5626
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_6978_6997
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_9040_9054
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_11665_11686
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_14558_14573
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_17985_18007
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_24305_24328
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_54_59
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_83_131
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_315_323
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_2_1107_1120
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_36_47
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_49_60
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_47_60
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_79_88
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_86_95
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_82_95
  · exact (mcycles_riseCap_valid_iff ..).mpr Collatz.RiseCaps.riseCap_3_122_135

theorem allCaps38_valid : ∀ c ∈ riseCaps30 ++ Collatz.MCycles.shortCaps, c.Valid := by
  intro c hc
  rcases List.mem_append.mp hc with h30 | hs
  · exact riseCaps30_valid c h30
  · exact shortCaps_valid c hs

end Collatz.MCyclesUnconditional

namespace Collatz.MCycles

/-- **Claim C07 (`m ≤ 111`)**: excludes all nontrivial `m`-cycles through `m ≤ 111`
given `VerifiedBelow (2 ^ 71)` alone, with zero cap hypotheses. -/
theorem noMCyclesUpTo_111_of_verified
    (hV : Collatz.VerifiedBelow (2 ^ 71)) : Collatz.NoMCyclesUpTo 111 :=
  noMCyclesUpTo_111_of_shortCaps Collatz.MCyclesUnconditional.shortCaps_valid hV

/-- **Claim C07 (`m ≤ 111`)** under Barina's `2075 * 2 ^ 60` verification threshold. -/
theorem noMCyclesUpTo_111_of_verified_2075
    (hV : Collatz.VerifiedBelow (2075 * 2 ^ 60)) : Collatz.NoMCyclesUpTo 111 :=
  noMCyclesUpTo_111_of_verified (verifiedBelow_mono (by decide) hV)

/-- **Unconditional exclusion of nontrivial `m`-cycles through `m ≤ 39`**
from kernel-certified `shortCaps` and `VerifiedBelow (2 ^ 26)`. -/
theorem noMCyclesUpTo_39 : Collatz.NoMCyclesUpTo 39 :=
  noMCyclesUpTo_39_of_shortCaps Collatz.MCyclesUnconditional.shortCaps_valid

/-- **Unconditional exclusion of nontrivial `m`-cycles through `m ≤ 42`**
(zero hypotheses, combining `VerifiedBelow (2 ^ 26)` from `Collatz.ResidueSieve` with
the 38 kernel-certified 2-rise and 3-rise caps `riseCaps30 ++ shortCaps`). -/
theorem noMCyclesUpTo_42 : Collatz.NoMCyclesUpTo 42 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10 ^ 16) 42
    heightGrid26 fareyRows21 (Collatz.MCyclesUnconditional.riseCaps30 ++ shortCaps)
    (by decide) verifiedBelow_2pow26 height_slack_26_le
    Collatz.MCyclesUnconditional.allCaps38_valid (by decide +kernel)

end Collatz.MCycles
